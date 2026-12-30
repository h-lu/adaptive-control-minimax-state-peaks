module

public import PeakReview.Proofs.Edge16S101.Part00044

/-! Terminal root 16. The kernel checks every transition on 168,302 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_79 : Block.ok 16 data17_79 :=
  Block.pass (b := (Block.add (Block.part data18_106 3063 935) (Block.add data18_107 (Block.part data18_108 0 581)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_106 3063 935 (by decide +kernel)) (Block.ok.add holds18_107 (Block.ok.part holds18_108 0 581 (by decide +kernel))))

theorem holds17_78 : Block.ok 16 data17_78 :=
  Block.pass (b := (Block.add (Block.part data18_105 1596 2403) (Block.part data18_106 0 3063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_105 1596 2403 (by decide +kernel)) (Block.ok.part holds18_106 0 3063 (by decide +kernel)))

theorem holds17_77 : Block.ok 16 data17_77 :=
  Block.pass (b := (Block.add (Block.part data18_103 3944 55) (Block.add data18_104 (Block.part data18_105 0 1596)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_103 3944 55 (by decide +kernel)) (Block.ok.add holds18_104 (Block.ok.part holds18_105 0 1596 (by decide +kernel))))

theorem holds17_76 : Block.ok 16 data17_76 :=
  Block.pass (b := (Block.add (Block.part data18_102 2414 1585) (Block.part data18_103 0 3944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_102 2414 1585 (by decide +kernel)) (Block.ok.part holds18_103 0 3944 (by decide +kernel)))

theorem holds17_75 : Block.ok 16 data17_75 :=
  Block.pass (b := (Block.add (Block.part data18_101 774 3224) (Block.part data18_102 0 2414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_101 774 3224 (by decide +kernel)) (Block.ok.part holds18_102 0 2414 (by decide +kernel)))

theorem holds17_74 : Block.ok 16 data17_74 :=
  Block.pass (b := (Block.add (Block.part data18_99 3195 804) (Block.add data18_100 (Block.part data18_101 0 774)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_99 3195 804 (by decide +kernel)) (Block.ok.add holds18_100 (Block.ok.part holds18_101 0 774 (by decide +kernel))))

theorem holds17_73 : Block.ok 16 data17_73 :=
  Block.pass (b := (Block.add (Block.part data18_98 1476 2522) (Block.part data18_99 0 3195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_98 1476 2522 (by decide +kernel)) (Block.ok.part holds18_99 0 3195 (by decide +kernel)))

theorem holds17_72 : Block.ok 16 data17_72 :=
  Block.pass (b := (Block.add (Block.part data18_96 3813 185) (Block.add data18_97 (Block.part data18_98 0 1476)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_96 3813 185 (by decide +kernel)) (Block.ok.add holds18_97 (Block.ok.part holds18_98 0 1476 (by decide +kernel))))

theorem holds17_71 : Block.ok 16 data17_71 :=
  Block.pass (b := (Block.add (Block.part data18_95 2127 1872) (Block.part data18_96 0 3813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_95 2127 1872 (by decide +kernel)) (Block.ok.part holds18_96 0 3813 (by decide +kernel)))

theorem holds17_70 : Block.ok 16 data17_70 :=
  Block.pass (b := (Block.add (Block.part data18_94 439 3560) (Block.part data18_95 0 2127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_94 439 3560 (by decide +kernel)) (Block.ok.part holds18_95 0 2127 (by decide +kernel)))

theorem holds17_69 : Block.ok 16 data17_69 :=
  Block.pass (b := (Block.add (Block.part data18_92 2686 1313) (Block.add data18_93 (Block.part data18_94 0 439)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_92 2686 1313 (by decide +kernel)) (Block.ok.add holds18_93 (Block.ok.part holds18_94 0 439 (by decide +kernel))))

theorem holds17_68 : Block.ok 16 data17_68 :=
  Block.pass (b := (Block.add (Block.part data18_91 1004 2995) (Block.part data18_92 0 2686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_91 1004 2995 (by decide +kernel)) (Block.ok.part holds18_92 0 2686 (by decide +kernel)))

theorem holds17_67 : Block.ok 16 data17_67 :=
  Block.pass (b := (Block.add (Block.part data18_89 3174 825) (Block.add data18_90 (Block.part data18_91 0 1004)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_89 3174 825 (by decide +kernel)) (Block.ok.add holds18_90 (Block.ok.part holds18_91 0 1004 (by decide +kernel))))

theorem holds17_66 : Block.ok 16 data17_66 :=
  Block.pass (b := (Block.add (Block.part data18_88 1444 2554) (Block.part data18_89 0 3174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_88 1444 2554 (by decide +kernel)) (Block.ok.part holds18_89 0 3174 (by decide +kernel)))

theorem holds17_65 : Block.ok 16 data17_65 :=
  Block.pass (b := (Block.add (Block.part data18_86 3807 192) (Block.add data18_87 (Block.part data18_88 0 1444)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_86 3807 192 (by decide +kernel)) (Block.ok.add holds18_87 (Block.ok.part holds18_88 0 1444 (by decide +kernel))))

theorem holds17_64 : Block.ok 16 data17_64 :=
  Block.pass (b := (Block.add (Block.part data18_85 2033 1965) (Block.part data18_86 0 3807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_85 2033 1965 (by decide +kernel)) (Block.ok.part holds18_86 0 3807 (by decide +kernel)))

theorem holds17_63 : Block.ok 16 data17_63 :=
  Block.pass (b := (Block.add (Block.part data18_84 339 3660) (Block.part data18_85 0 2033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_84 339 3660 (by decide +kernel)) (Block.ok.part holds18_85 0 2033 (by decide +kernel)))

theorem holds17_62 : Block.ok 16 data17_62 :=
  Block.pass (b := (Block.add (Block.part data18_82 2717 1281) (Block.add data18_83 (Block.part data18_84 0 339)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_82 2717 1281 (by decide +kernel)) (Block.ok.add holds18_83 (Block.ok.part holds18_84 0 339 (by decide +kernel))))

theorem holds17_61 : Block.ok 16 data17_61 :=
  Block.pass (b := (Block.add (Block.part data18_81 947 3052) (Block.part data18_82 0 2717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_81 947 3052 (by decide +kernel)) (Block.ok.part holds18_82 0 2717 (by decide +kernel)))

theorem holds17_60 : Block.ok 16 data17_60 :=
  Block.pass (b := (Block.add (Block.part data18_79 3286 713) (Block.add data18_80 (Block.part data18_81 0 947)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_79 3286 713 (by decide +kernel)) (Block.ok.add holds18_80 (Block.ok.part holds18_81 0 947 (by decide +kernel))))

theorem holds17_59 : Block.ok 16 data17_59 :=
  Block.pass (b := (Block.add (Block.part data18_78 1733 2266) (Block.part data18_79 0 3286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_78 1733 2266 (by decide +kernel)) (Block.ok.part holds18_79 0 3286 (by decide +kernel)))

theorem holds17_58 : Block.ok 16 data17_58 :=
  Block.pass (b := (Block.add (Block.part data18_77 12 3986) (Block.part data18_78 0 1733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_77 12 3986 (by decide +kernel)) (Block.ok.part holds18_78 0 1733 (by decide +kernel)))

theorem holds17_57 : Block.ok 16 data17_57 :=
  Block.pass (b := (Block.add (Block.part data18_75 2412 1587) (Block.add data18_76 (Block.part data18_77 0 12)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_75 2412 1587 (by decide +kernel)) (Block.ok.add holds18_76 (Block.ok.part holds18_77 0 12 (by decide +kernel))))

theorem holds17_56 : Block.ok 16 data17_56 :=
  Block.pass (b := (Block.add (Block.part data18_74 855 3143) (Block.part data18_75 0 2412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_74 855 3143 (by decide +kernel)) (Block.ok.part holds18_75 0 2412 (by decide +kernel)))

theorem holds17_55 : Block.ok 16 data17_55 :=
  Block.pass (b := (Block.add (Block.part data18_72 3296 702) (Block.add data18_73 (Block.part data18_74 0 855)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_72 3296 702 (by decide +kernel)) (Block.ok.add holds18_73 (Block.ok.part holds18_74 0 855 (by decide +kernel))))

theorem holds17_54 : Block.ok 16 data17_54 :=
  Block.pass (b := (Block.add (Block.part data18_71 1966 2033) (Block.part data18_72 0 3296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_71 1966 2033 (by decide +kernel)) (Block.ok.part holds18_72 0 3296 (by decide +kernel)))

theorem holds17_53 : Block.ok 16 data17_53 :=
  Block.pass (b := (Block.add (Block.part data18_70 431 3568) (Block.part data18_71 0 1966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_70 431 3568 (by decide +kernel)) (Block.ok.part holds18_71 0 1966 (by decide +kernel)))

theorem holds17_52 : Block.ok 16 data17_52 :=
  Block.pass (b := (Block.add (Block.part data18_68 2987 1012) (Block.add data18_69 (Block.part data18_70 0 431)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_68 2987 1012 (by decide +kernel)) (Block.ok.add holds18_69 (Block.ok.part holds18_70 0 431 (by decide +kernel))))

theorem holds17_51 : Block.ok 16 data17_51 :=
  Block.pass (b := (Block.add (Block.part data18_67 1589 2410) (Block.part data18_68 0 2987))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_67 1589 2410 (by decide +kernel)) (Block.ok.part holds18_68 0 2987 (by decide +kernel)))

theorem holds17_50 : Block.ok 16 data17_50 :=
  Block.pass (b := (Block.add (Block.part data18_65 3984 15) (Block.add data18_66 (Block.part data18_67 0 1589)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_65 3984 15 (by decide +kernel)) (Block.ok.add holds18_66 (Block.ok.part holds18_67 0 1589 (by decide +kernel))))

theorem holds17_49 : Block.ok 16 data17_49 :=
  Block.pass (b := (Block.add (Block.part data18_64 2421 1577) (Block.part data18_65 0 3984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_64 2421 1577 (by decide +kernel)) (Block.ok.part holds18_65 0 3984 (by decide +kernel)))

theorem holds17_48 : Block.ok 16 data17_48 :=
  Block.pass (b := (Block.add (Block.part data18_63 950 3049) (Block.part data18_64 0 2421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_63 950 3049 (by decide +kernel)) (Block.ok.part holds18_64 0 2421 (by decide +kernel)))

theorem holds17_47 : Block.ok 16 data17_47 :=
  Block.pass (b := (Block.add (Block.part data18_61 3366 632) (Block.add data18_62 (Block.part data18_63 0 950)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_61 3366 632 (by decide +kernel)) (Block.ok.add holds18_62 (Block.ok.part holds18_63 0 950 (by decide +kernel))))

theorem holds17_46 : Block.ok 16 data17_46 :=
  Block.pass (b := (Block.add (Block.part data18_60 1822 2177) (Block.part data18_61 0 3366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_60 1822 2177 (by decide +kernel)) (Block.ok.part holds18_61 0 3366 (by decide +kernel)))

theorem holds17_45 : Block.ok 16 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_59 607 3392) (Block.part data18_60 0 1822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_59 607 3392 (by decide +kernel)) (Block.ok.part holds18_60 0 1822 (by decide +kernel)))

theorem holds17_44 : Block.ok 16 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_57 3187 812) (Block.add data18_58 (Block.part data18_59 0 607)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_57 3187 812 (by decide +kernel)) (Block.ok.add holds18_58 (Block.ok.part holds18_59 0 607 (by decide +kernel))))

theorem holds17_43 : Block.ok 16 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_56 1627 2371) (Block.part data18_57 0 3187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_56 1627 2371 (by decide +kernel)) (Block.ok.part holds18_57 0 3187 (by decide +kernel)))

theorem holds17_42 : Block.ok 16 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_55 76 3923) (Block.part data18_56 0 1627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_55 76 3923 (by decide +kernel)) (Block.ok.part holds18_56 0 1627 (by decide +kernel)))

theorem holds17_41 : Block.ok 16 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_53 2604 1394) (Block.add data18_54 (Block.part data18_55 0 76)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 2604 1394 (by decide +kernel)) (Block.ok.add holds18_54 (Block.ok.part holds18_55 0 76 (by decide +kernel))))

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_52 1035 2964) (Block.part data18_53 0 2604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_52 1035 2964 (by decide +kernel)) (Block.ok.part holds18_53 0 2604 (by decide +kernel)))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_50 3741 257) (Block.add data18_51 (Block.part data18_52 0 1035)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 3741 257 (by decide +kernel)) (Block.ok.add holds18_51 (Block.ok.part holds18_52 0 1035 (by decide +kernel))))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_49 2185 1814) (Block.part data18_50 0 3741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 2185 1814 (by decide +kernel)) (Block.ok.part holds18_50 0 3741 (by decide +kernel)))
