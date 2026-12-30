module

public import PeakReview.Proofs.Edge16S089.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,269 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_65 : Block.ok 16 data18_65 :=
  Block.pass (b := (Block.add (Block.part data19_75 3314 677) (Block.part data19_76 0 3888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_75 3314 677 (by decide +kernel)) (Block.ok.part holds19_76 0 3888 (by decide +kernel)))

theorem holds18_64 : Block.ok 16 data18_64 :=
  Block.pass (b := (Block.add (Block.part data19_74 2653 1339) (Block.part data19_75 0 3314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_74 2653 1339 (by decide +kernel)) (Block.ok.part holds19_75 0 3314 (by decide +kernel)))

theorem holds18_63 : Block.ok 16 data18_63 :=
  Block.pass (b := (Block.add (Block.part data19_73 1940 2052) (Block.part data19_74 0 2653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_73 1940 2052 (by decide +kernel)) (Block.ok.part holds19_74 0 2653 (by decide +kernel)))

theorem holds18_62 : Block.ok 16 data18_62 :=
  Block.pass (b := (Block.add (Block.part data19_72 1279 2713) (Block.part data19_73 0 1940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_72 1279 2713 (by decide +kernel)) (Block.ok.part holds19_73 0 1940 (by decide +kernel)))

theorem holds18_61 : Block.ok 16 data18_61 :=
  Block.pass (b := (Block.add (Block.part data19_71 657 3334) (Block.part data19_72 0 1279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_71 657 3334 (by decide +kernel)) (Block.ok.part holds19_72 0 1279 (by decide +kernel)))

theorem holds18_60 : Block.ok 16 data18_60 :=
  Block.pass (b := (Block.add (Block.part data19_69 3984 8) (Block.add data19_70 (Block.part data19_71 0 657)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_69 3984 8 (by decide +kernel)) (Block.ok.add holds19_70 (Block.ok.part holds19_71 0 657 (by decide +kernel))))

theorem holds18_59 : Block.ok 16 data18_59 :=
  Block.pass (b := (Block.add (Block.part data19_68 3156 836) (Block.part data19_69 0 3984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_68 3156 836 (by decide +kernel)) (Block.ok.part holds19_69 0 3984 (by decide +kernel)))

theorem holds18_58 : Block.ok 16 data18_58 :=
  Block.pass (b := (Block.add (Block.part data19_67 2349 1642) (Block.part data19_68 0 3156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_67 2349 1642 (by decide +kernel)) (Block.ok.part holds19_68 0 3156 (by decide +kernel)))

theorem holds18_57 : Block.ok 16 data18_57 :=
  Block.pass (b := (Block.add (Block.part data19_66 1600 2392) (Block.part data19_67 0 2349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_66 1600 2392 (by decide +kernel)) (Block.ok.part holds19_67 0 2349 (by decide +kernel)))

theorem holds18_56 : Block.ok 16 data18_56 :=
  Block.pass (b := (Block.add (Block.part data19_65 680 3312) (Block.part data19_66 0 1600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_65 680 3312 (by decide +kernel)) (Block.ok.part holds19_66 0 1600 (by decide +kernel)))

theorem holds18_55 : Block.ok 16 data18_55 :=
  Block.pass (b := (Block.add (Block.part data19_63 3792 199) (Block.add data19_64 (Block.part data19_65 0 680)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_63 3792 199 (by decide +kernel)) (Block.ok.add holds19_64 (Block.ok.part holds19_65 0 680 (by decide +kernel))))

theorem holds18_54 : Block.ok 16 data18_54 :=
  Block.pass (b := (Block.add (Block.part data19_62 3005 987) (Block.part data19_63 0 3792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_62 3005 987 (by decide +kernel)) (Block.ok.part holds19_63 0 3792 (by decide +kernel)))

theorem holds18_53 : Block.ok 16 data18_53 :=
  Block.pass (b := (Block.add (Block.part data19_61 2204 1788) (Block.part data19_62 0 3005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_61 2204 1788 (by decide +kernel)) (Block.ok.part holds19_62 0 3005 (by decide +kernel)))

theorem holds18_52 : Block.ok 16 data18_52 :=
  Block.pass (b := (Block.add (Block.part data19_60 1449 2543) (Block.part data19_61 0 2204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_60 1449 2543 (by decide +kernel)) (Block.ok.part holds19_61 0 2204 (by decide +kernel)))

theorem holds18_51 : Block.ok 16 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_59 760 3232) (Block.part data19_60 0 1449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_59 760 3232 (by decide +kernel)) (Block.ok.part holds19_60 0 1449 (by decide +kernel)))

theorem holds18_50 : Block.ok 16 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_58 142 3849) (Block.part data19_59 0 760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_58 142 3849 (by decide +kernel)) (Block.ok.part holds19_59 0 760 (by decide +kernel)))

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_56 3487 505) (Block.add data19_57 (Block.part data19_58 0 142)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_56 3487 505 (by decide +kernel)) (Block.ok.add holds19_57 (Block.ok.part holds19_58 0 142 (by decide +kernel))))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_55 2774 1218) (Block.part data19_56 0 3487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 2774 1218 (by decide +kernel)) (Block.ok.part holds19_56 0 3487 (by decide +kernel)))

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_54 2044 1947) (Block.part data19_55 0 2774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 2044 1947 (by decide +kernel)) (Block.ok.part holds19_55 0 2774 (by decide +kernel)))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_53 1319 2673) (Block.part data19_54 0 2044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_53 1319 2673 (by decide +kernel)) (Block.ok.part holds19_54 0 2044 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_52 564 3428) (Block.part data19_53 0 1319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 564 3428 (by decide +kernel)) (Block.ok.part holds19_53 0 1319 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_50 3847 144) (Block.add data19_51 (Block.part data19_52 0 564)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 3847 144 (by decide +kernel)) (Block.ok.add holds19_51 (Block.ok.part holds19_52 0 564 (by decide +kernel))))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_49 3069 923) (Block.part data19_50 0 3847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 3069 923 (by decide +kernel)) (Block.ok.part holds19_50 0 3847 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_48 2484 1508) (Block.part data19_49 0 3069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 2484 1508 (by decide +kernel)) (Block.ok.part holds19_49 0 3069 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_47 1837 2155) (Block.part data19_48 0 2484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 1837 2155 (by decide +kernel)) (Block.ok.part holds19_48 0 2484 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_46 1279 2712) (Block.part data19_47 0 1837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 1279 2712 (by decide +kernel)) (Block.ok.part holds19_47 0 1837 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_45 734 3258) (Block.part data19_46 0 1279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 734 3258 (by decide +kernel)) (Block.ok.part holds19_46 0 1279 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_44 144 3848) (Block.part data19_45 0 734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 144 3848 (by decide +kernel)) (Block.ok.part holds19_45 0 734 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_42 3526 465) (Block.add data19_43 (Block.part data19_44 0 144)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 3526 465 (by decide +kernel)) (Block.ok.add holds19_43 (Block.ok.part holds19_44 0 144 (by decide +kernel))))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_41 2878 1114) (Block.part data19_42 0 3526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 2878 1114 (by decide +kernel)) (Block.ok.part holds19_42 0 3526 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_40 2190 1802) (Block.part data19_41 0 2878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 2190 1802 (by decide +kernel)) (Block.ok.part holds19_41 0 2878 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_39 1504 2488) (Block.part data19_40 0 2190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 1504 2488 (by decide +kernel)) (Block.ok.part holds19_40 0 2190 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_38 755 3237) (Block.part data19_39 0 1504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 755 3237 (by decide +kernel)) (Block.ok.part holds19_39 0 1504 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_37 27 3964) (Block.part data19_38 0 755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 27 3964 (by decide +kernel)) (Block.ok.part holds19_38 0 755 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_35 3307 685) (Block.add data19_36 (Block.part data19_37 0 27)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 3307 685 (by decide +kernel)) (Block.ok.add holds19_36 (Block.ok.part holds19_37 0 27 (by decide +kernel))))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_34 2504 1488) (Block.part data19_35 0 3307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 2504 1488 (by decide +kernel)) (Block.ok.part holds19_35 0 3307 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_33 1758 2233) (Block.part data19_34 0 2504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 1758 2233 (by decide +kernel)) (Block.ok.part holds19_34 0 2504 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_32 961 3031) (Block.part data19_33 0 1758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 961 3031 (by decide +kernel)) (Block.ok.part holds19_33 0 1758 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_31 281 3711) (Block.part data19_32 0 961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 281 3711 (by decide +kernel)) (Block.ok.part holds19_32 0 961 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_29 3518 473) (Block.add data19_30 (Block.part data19_31 0 281)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 3518 473 (by decide +kernel)) (Block.ok.add holds19_30 (Block.ok.part holds19_31 0 281 (by decide +kernel))))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_28 2766 1226) (Block.part data19_29 0 3518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 2766 1226 (by decide +kernel)) (Block.ok.part holds19_29 0 3518 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_27 2035 1957) (Block.part data19_28 0 2766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 2035 1957 (by decide +kernel)) (Block.ok.part holds19_28 0 2766 (by decide +kernel)))
