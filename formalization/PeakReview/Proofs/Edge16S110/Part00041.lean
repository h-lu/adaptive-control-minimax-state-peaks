module

public import PeakReview.Proofs.Edge16S110.Part00034

/-! Terminal root 16. The kernel checks every transition on 167,973 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_60 : Block.ok 16 data18_60 :=
  Block.pass (b := (Block.add (Block.part data19_76 507 3514) (Block.part data19_77 0 2004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_76 507 3514 (by decide +kernel)) (Block.ok.part holds19_77 0 2004 (by decide +kernel)))

theorem holds18_59 : Block.ok 16 data18_59 :=
  Block.pass (b := (Block.add (Block.part data19_74 3101 920) (Block.add data19_75 (Block.part data19_76 0 507)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_74 3101 920 (by decide +kernel)) (Block.ok.add holds19_75 (Block.ok.part holds19_76 0 507 (by decide +kernel))))

theorem holds18_58 : Block.ok 16 data18_58 :=
  Block.pass (b := (Block.add (Block.part data19_73 1671 2350) (Block.part data19_74 0 3101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_73 1671 2350 (by decide +kernel)) (Block.ok.part holds19_74 0 3101 (by decide +kernel)))

theorem holds18_57 : Block.ok 16 data18_57 :=
  Block.pass (b := (Block.add (Block.part data19_72 337 3684) (Block.part data19_73 0 1671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_72 337 3684 (by decide +kernel)) (Block.ok.part holds19_73 0 1671 (by decide +kernel)))

theorem holds18_56 : Block.ok 16 data18_56 :=
  Block.pass (b := (Block.add (Block.part data19_70 2899 1122) (Block.add data19_71 (Block.part data19_72 0 337)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_70 2899 1122 (by decide +kernel)) (Block.ok.add holds19_71 (Block.ok.part holds19_72 0 337 (by decide +kernel))))

theorem holds18_55 : Block.ok 16 data18_55 :=
  Block.pass (b := (Block.add (Block.part data19_69 1696 2325) (Block.part data19_70 0 2899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_69 1696 2325 (by decide +kernel)) (Block.ok.part holds19_70 0 2899 (by decide +kernel)))

theorem holds18_54 : Block.ok 16 data18_54 :=
  Block.pass (b := (Block.add (Block.part data19_68 364 3657) (Block.part data19_69 0 1696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_68 364 3657 (by decide +kernel)) (Block.ok.part holds19_69 0 1696 (by decide +kernel)))

theorem holds18_53 : Block.ok 16 data18_53 :=
  Block.pass (b := (Block.add (Block.part data19_66 3075 945) (Block.add data19_67 (Block.part data19_68 0 364)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_66 3075 945 (by decide +kernel)) (Block.ok.add holds19_67 (Block.ok.part holds19_68 0 364 (by decide +kernel))))

theorem holds18_52 : Block.ok 16 data18_52 :=
  Block.pass (b := (Block.add (Block.part data19_65 1833 2188) (Block.part data19_66 0 3075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_65 1833 2188 (by decide +kernel)) (Block.ok.part holds19_66 0 3075 (by decide +kernel)))

theorem holds18_51 : Block.ok 16 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_64 573 3448) (Block.part data19_65 0 1833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_64 573 3448 (by decide +kernel)) (Block.ok.part holds19_65 0 1833 (by decide +kernel)))

theorem holds18_50 : Block.ok 16 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_62 3402 619) (Block.add data19_63 (Block.part data19_64 0 573)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_62 3402 619 (by decide +kernel)) (Block.ok.add holds19_63 (Block.ok.part holds19_64 0 573 (by decide +kernel))))

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_61 2112 1909) (Block.part data19_62 0 3402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_61 2112 1909 (by decide +kernel)) (Block.ok.part holds19_62 0 3402 (by decide +kernel)))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_60 809 3212) (Block.part data19_61 0 2112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_60 809 3212 (by decide +kernel)) (Block.ok.part holds19_61 0 2112 (by decide +kernel)))

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_58 3691 330) (Block.add data19_59 (Block.part data19_60 0 809)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_58 3691 330 (by decide +kernel)) (Block.ok.add holds19_59 (Block.ok.part holds19_60 0 809 (by decide +kernel))))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_57 2584 1437) (Block.part data19_58 0 3691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_57 2584 1437 (by decide +kernel)) (Block.ok.part holds19_58 0 3691 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_56 1369 2652) (Block.part data19_57 0 2584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_56 1369 2652 (by decide +kernel)) (Block.ok.part holds19_57 0 2584 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_55 190 3831) (Block.part data19_56 0 1369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 190 3831 (by decide +kernel)) (Block.ok.part holds19_56 0 1369 (by decide +kernel)))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_53 3088 933) (Block.add data19_54 (Block.part data19_55 0 190)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_53 3088 933 (by decide +kernel)) (Block.ok.add holds19_54 (Block.ok.part holds19_55 0 190 (by decide +kernel))))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_52 1967 2054) (Block.part data19_53 0 3088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 1967 2054 (by decide +kernel)) (Block.ok.part holds19_53 0 3088 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_51 801 3220) (Block.part data19_52 0 1967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 801 3220 (by decide +kernel)) (Block.ok.part holds19_52 0 1967 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_49 3584 437) (Block.add data19_50 (Block.part data19_51 0 801)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 3584 437 (by decide +kernel)) (Block.ok.add holds19_50 (Block.ok.part holds19_51 0 801 (by decide +kernel))))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_48 2529 1492) (Block.part data19_49 0 3584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 2529 1492 (by decide +kernel)) (Block.ok.part holds19_49 0 3584 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_47 1488 2533) (Block.part data19_48 0 2529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 1488 2533 (by decide +kernel)) (Block.ok.part holds19_48 0 2529 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_46 308 3713) (Block.part data19_47 0 1488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 308 3713 (by decide +kernel)) (Block.ok.part holds19_47 0 1488 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_44 3230 790) (Block.add data19_45 (Block.part data19_46 0 308)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 3230 790 (by decide +kernel)) (Block.ok.add holds19_45 (Block.ok.part holds19_46 0 308 (by decide +kernel))))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_43 2044 1977) (Block.part data19_44 0 3230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 2044 1977 (by decide +kernel)) (Block.ok.part holds19_44 0 3230 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_42 958 3063) (Block.part data19_43 0 2044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 958 3063 (by decide +kernel)) (Block.ok.part holds19_43 0 2044 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_40 3909 112) (Block.add data19_41 (Block.part data19_42 0 958)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 3909 112 (by decide +kernel)) (Block.ok.add holds19_41 (Block.ok.part holds19_42 0 958 (by decide +kernel))))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_39 2774 1247) (Block.part data19_40 0 3909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 2774 1247 (by decide +kernel)) (Block.ok.part holds19_40 0 3909 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_38 1872 2149) (Block.part data19_39 0 2774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 1872 2149 (by decide +kernel)) (Block.ok.part holds19_39 0 2774 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_37 784 3237) (Block.part data19_38 0 1872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 784 3237 (by decide +kernel)) (Block.ok.part holds19_38 0 1872 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_35 3718 303) (Block.add data19_36 (Block.part data19_37 0 784)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 3718 303 (by decide +kernel)) (Block.ok.add holds19_36 (Block.ok.part holds19_37 0 784 (by decide +kernel))))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_34 2728 1293) (Block.part data19_35 0 3718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 2728 1293 (by decide +kernel)) (Block.ok.part holds19_35 0 3718 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_33 1686 2335) (Block.part data19_34 0 2728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 1686 2335 (by decide +kernel)) (Block.ok.part holds19_34 0 2728 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_32 715 3306) (Block.part data19_33 0 1686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 715 3306 (by decide +kernel)) (Block.ok.part holds19_33 0 1686 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_30 3665 356) (Block.add data19_31 (Block.part data19_32 0 715)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 3665 356 (by decide +kernel)) (Block.ok.add holds19_31 (Block.ok.part holds19_32 0 715 (by decide +kernel))))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_29 2661 1360) (Block.part data19_30 0 3665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 2661 1360 (by decide +kernel)) (Block.ok.part holds19_30 0 3665 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_28 1795 2226) (Block.part data19_29 0 2661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 1795 2226 (by decide +kernel)) (Block.ok.part holds19_29 0 2661 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_27 770 3251) (Block.part data19_28 0 1795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 770 3251 (by decide +kernel)) (Block.ok.part holds19_28 0 1795 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_25 3756 265) (Block.add data19_26 (Block.part data19_27 0 770)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3756 265 (by decide +kernel)) (Block.ok.add holds19_26 (Block.ok.part holds19_27 0 770 (by decide +kernel))))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_24 2688 1333) (Block.part data19_25 0 3756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 2688 1333 (by decide +kernel)) (Block.ok.part holds19_25 0 3756 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_23 1576 2445) (Block.part data19_24 0 2688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 1576 2445 (by decide +kernel)) (Block.ok.part holds19_24 0 2688 (by decide +kernel)))
