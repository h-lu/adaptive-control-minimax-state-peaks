module

public import PeakReview.Proofs.Edge16S104.Part00027

/-! Terminal root 16. The kernel checks every transition on 168,844 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_89 : Block.ok 16 data18_89 :=
  Block.pass (b := (Block.add (Block.part data19_118 164 3853) (Block.part data19_119 0 1906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_118 164 3853 (by decide +kernel)) (Block.ok.part holds19_119 0 1906 (by decide +kernel)))

theorem holds18_88 : Block.ok 16 data18_88 :=
  Block.pass (b := (Block.add (Block.part data19_116 2405 1611) (Block.add data19_117 (Block.part data19_118 0 164)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_116 2405 1611 (by decide +kernel)) (Block.ok.add holds19_117 (Block.ok.part holds19_118 0 164 (by decide +kernel))))

theorem holds18_87 : Block.ok 16 data18_87 :=
  Block.pass (b := (Block.add (Block.part data19_115 787 3230) (Block.part data19_116 0 2405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_115 787 3230 (by decide +kernel)) (Block.ok.part holds19_116 0 2405 (by decide +kernel)))

theorem holds18_86 : Block.ok 16 data18_86 :=
  Block.pass (b := (Block.add (Block.part data19_113 3141 875) (Block.add data19_114 (Block.part data19_115 0 787)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_113 3141 875 (by decide +kernel)) (Block.ok.add holds19_114 (Block.ok.part holds19_115 0 787 (by decide +kernel))))

theorem holds18_85 : Block.ok 16 data18_85 :=
  Block.pass (b := (Block.add (Block.part data19_112 1438 2579) (Block.part data19_113 0 3141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_112 1438 2579 (by decide +kernel)) (Block.ok.part holds19_113 0 3141 (by decide +kernel)))

theorem holds18_84 : Block.ok 16 data18_84 :=
  Block.pass (b := (Block.add (Block.part data19_110 3848 168) (Block.add data19_111 (Block.part data19_112 0 1438)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_110 3848 168 (by decide +kernel)) (Block.ok.add holds19_111 (Block.ok.part holds19_112 0 1438 (by decide +kernel))))

theorem holds18_83 : Block.ok 16 data18_83 :=
  Block.pass (b := (Block.add (Block.part data19_109 2220 1797) (Block.part data19_110 0 3848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_109 2220 1797 (by decide +kernel)) (Block.ok.part holds19_110 0 3848 (by decide +kernel)))

theorem holds18_82 : Block.ok 16 data18_82 :=
  Block.pass (b := (Block.add (Block.part data19_108 469 3548) (Block.part data19_109 0 2220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_108 469 3548 (by decide +kernel)) (Block.ok.part holds19_109 0 2220 (by decide +kernel)))

theorem holds18_81 : Block.ok 16 data18_81 :=
  Block.pass (b := (Block.add (Block.part data19_106 2582 1435) (Block.add data19_107 (Block.part data19_108 0 469)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_106 2582 1435 (by decide +kernel)) (Block.ok.add holds19_107 (Block.ok.part holds19_108 0 469 (by decide +kernel))))

theorem holds18_80 : Block.ok 16 data18_80 :=
  Block.pass (b := (Block.add (Block.part data19_105 818 3199) (Block.part data19_106 0 2582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_105 818 3199 (by decide +kernel)) (Block.ok.part holds19_106 0 2582 (by decide +kernel)))

theorem holds18_79 : Block.ok 16 data18_79 :=
  Block.pass (b := (Block.add (Block.part data19_103 3071 945) (Block.add data19_104 (Block.part data19_105 0 818)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_103 3071 945 (by decide +kernel)) (Block.ok.add holds19_104 (Block.ok.part holds19_105 0 818 (by decide +kernel))))

theorem holds18_78 : Block.ok 16 data18_78 :=
  Block.pass (b := (Block.add (Block.part data19_102 1289 2728) (Block.part data19_103 0 3071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_102 1289 2728 (by decide +kernel)) (Block.ok.part holds19_103 0 3071 (by decide +kernel)))

theorem holds18_77 : Block.ok 16 data18_77 :=
  Block.pass (b := (Block.add (Block.part data19_100 3585 431) (Block.add data19_101 (Block.part data19_102 0 1289)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_100 3585 431 (by decide +kernel)) (Block.ok.add holds19_101 (Block.ok.part holds19_102 0 1289 (by decide +kernel))))

theorem holds18_76 : Block.ok 16 data18_76 :=
  Block.pass (b := (Block.add (Block.part data19_99 1854 2163) (Block.part data19_100 0 3585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_99 1854 2163 (by decide +kernel)) (Block.ok.part holds19_100 0 3585 (by decide +kernel)))

theorem holds18_75 : Block.ok 16 data18_75 :=
  Block.pass (b := (Block.add (Block.part data19_98 18 3999) (Block.part data19_99 0 1854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_98 18 3999 (by decide +kernel)) (Block.ok.part holds19_99 0 1854 (by decide +kernel)))

theorem holds18_74 : Block.ok 16 data18_74 :=
  Block.pass (b := (Block.add (Block.part data19_96 2373 1644) (Block.add data19_97 (Block.part data19_98 0 18)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_96 2373 1644 (by decide +kernel)) (Block.ok.add holds19_97 (Block.ok.part holds19_98 0 18 (by decide +kernel))))

theorem holds18_73 : Block.ok 16 data18_73 :=
  Block.pass (b := (Block.add (Block.part data19_95 865 3152) (Block.part data19_96 0 2373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_95 865 3152 (by decide +kernel)) (Block.ok.part holds19_96 0 2373 (by decide +kernel)))

theorem holds18_72 : Block.ok 16 data18_72 :=
  Block.pass (b := (Block.add (Block.part data19_93 3256 761) (Block.add data19_94 (Block.part data19_95 0 865)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_93 3256 761 (by decide +kernel)) (Block.ok.add holds19_94 (Block.ok.part holds19_95 0 865 (by decide +kernel))))

theorem holds18_71 : Block.ok 16 data18_71 :=
  Block.pass (b := (Block.add (Block.part data19_92 1658 2359) (Block.part data19_93 0 3256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_92 1658 2359 (by decide +kernel)) (Block.ok.part holds19_93 0 3256 (by decide +kernel)))

theorem holds18_70 : Block.ok 16 data18_70 :=
  Block.pass (b := (Block.add (Block.part data19_91 40 3976) (Block.part data19_92 0 1658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_91 40 3976 (by decide +kernel)) (Block.ok.part holds19_92 0 1658 (by decide +kernel)))

theorem holds18_69 : Block.ok 16 data18_69 :=
  Block.pass (b := (Block.add (Block.part data19_89 2450 1567) (Block.add data19_90 (Block.part data19_91 0 40)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_89 2450 1567 (by decide +kernel)) (Block.ok.add holds19_90 (Block.ok.part holds19_91 0 40 (by decide +kernel))))

theorem holds18_68 : Block.ok 16 data18_68 :=
  Block.pass (b := (Block.add (Block.part data19_88 818 3198) (Block.part data19_89 0 2450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_88 818 3198 (by decide +kernel)) (Block.ok.part holds19_89 0 2450 (by decide +kernel)))

theorem holds18_67 : Block.ok 16 data18_67 :=
  Block.pass (b := (Block.add (Block.part data19_86 3263 754) (Block.add data19_87 (Block.part data19_88 0 818)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_86 3263 754 (by decide +kernel)) (Block.ok.add holds19_87 (Block.ok.part holds19_88 0 818 (by decide +kernel))))

theorem holds18_66 : Block.ok 16 data18_66 :=
  Block.pass (b := (Block.add (Block.part data19_85 1658 2358) (Block.part data19_86 0 3263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_85 1658 2358 (by decide +kernel)) (Block.ok.part holds19_86 0 3263 (by decide +kernel)))

theorem holds18_65 : Block.ok 16 data18_65 :=
  Block.pass (b := (Block.add (Block.part data19_84 25 3992) (Block.part data19_85 0 1658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_84 25 3992 (by decide +kernel)) (Block.ok.part holds19_85 0 1658 (by decide +kernel)))

theorem holds18_64 : Block.ok 16 data18_64 :=
  Block.pass (b := (Block.add (Block.part data19_82 2465 1552) (Block.add data19_83 (Block.part data19_84 0 25)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_82 2465 1552 (by decide +kernel)) (Block.ok.add holds19_83 (Block.ok.part holds19_84 0 25 (by decide +kernel))))

theorem holds18_63 : Block.ok 16 data18_63 :=
  Block.pass (b := (Block.add (Block.part data19_81 1015 3001) (Block.part data19_82 0 2465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_81 1015 3001 (by decide +kernel)) (Block.ok.part holds19_82 0 2465 (by decide +kernel)))

theorem holds18_62 : Block.ok 16 data18_62 :=
  Block.pass (b := (Block.add (Block.part data19_79 3431 586) (Block.add data19_80 (Block.part data19_81 0 1015)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_79 3431 586 (by decide +kernel)) (Block.ok.add holds19_80 (Block.ok.part holds19_81 0 1015 (by decide +kernel))))

theorem holds18_61 : Block.ok 16 data18_61 :=
  Block.pass (b := (Block.add (Block.part data19_78 1861 2155) (Block.part data19_79 0 3431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_78 1861 2155 (by decide +kernel)) (Block.ok.part holds19_79 0 3431 (by decide +kernel)))

theorem holds18_60 : Block.ok 16 data18_60 :=
  Block.pass (b := (Block.add (Block.part data19_77 305 3712) (Block.part data19_78 0 1861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_77 305 3712 (by decide +kernel)) (Block.ok.part holds19_78 0 1861 (by decide +kernel)))

theorem holds18_59 : Block.ok 16 data18_59 :=
  Block.pass (b := (Block.add (Block.part data19_75 2853 1163) (Block.add data19_76 (Block.part data19_77 0 305)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_75 2853 1163 (by decide +kernel)) (Block.ok.add holds19_76 (Block.ok.part holds19_77 0 305 (by decide +kernel))))

theorem holds18_58 : Block.ok 16 data18_58 :=
  Block.pass (b := (Block.add (Block.part data19_74 1413 2604) (Block.part data19_75 0 2853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_74 1413 2604 (by decide +kernel)) (Block.ok.part holds19_75 0 2853 (by decide +kernel)))

theorem holds18_57 : Block.ok 16 data18_57 :=
  Block.pass (b := (Block.add (Block.part data19_72 4000 16) (Block.add data19_73 (Block.part data19_74 0 1413)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_72 4000 16 (by decide +kernel)) (Block.ok.add holds19_73 (Block.ok.part holds19_74 0 1413 (by decide +kernel))))

theorem holds18_56 : Block.ok 16 data18_56 :=
  Block.pass (b := (Block.add (Block.part data19_71 2702 1315) (Block.part data19_72 0 4000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_71 2702 1315 (by decide +kernel)) (Block.ok.part holds19_72 0 4000 (by decide +kernel)))

theorem holds18_55 : Block.ok 16 data18_55 :=
  Block.pass (b := (Block.add (Block.part data19_70 1391 2626) (Block.part data19_71 0 2702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_70 1391 2626 (by decide +kernel)) (Block.ok.part holds19_71 0 2702 (by decide +kernel)))

theorem holds18_54 : Block.ok 16 data18_54 :=
  Block.pass (b := (Block.add (Block.part data19_69 12 4004) (Block.part data19_70 0 1391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_69 12 4004 (by decide +kernel)) (Block.ok.part holds19_70 0 1391 (by decide +kernel)))

theorem holds18_53 : Block.ok 16 data18_53 :=
  Block.pass (b := (Block.add (Block.part data19_67 2603 1414) (Block.add data19_68 (Block.part data19_69 0 12)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_67 2603 1414 (by decide +kernel)) (Block.ok.add holds19_68 (Block.ok.part holds19_69 0 12 (by decide +kernel))))

theorem holds18_52 : Block.ok 16 data18_52 :=
  Block.pass (b := (Block.add (Block.part data19_66 1221 2795) (Block.part data19_67 0 2603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_66 1221 2795 (by decide +kernel)) (Block.ok.part holds19_67 0 2603 (by decide +kernel)))

theorem holds18_51 : Block.ok 16 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_64 3855 162) (Block.add data19_65 (Block.part data19_66 0 1221)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_64 3855 162 (by decide +kernel)) (Block.ok.add holds19_65 (Block.ok.part holds19_66 0 1221 (by decide +kernel))))

theorem holds18_50 : Block.ok 16 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_63 2385 1632) (Block.part data19_64 0 3855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_63 2385 1632 (by decide +kernel)) (Block.ok.part holds19_64 0 3855 (by decide +kernel)))

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_62 1140 2876) (Block.part data19_63 0 2385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_62 1140 2876 (by decide +kernel)) (Block.ok.part holds19_63 0 2385 (by decide +kernel)))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_60 3718 299) (Block.add data19_61 (Block.part data19_62 0 1140)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_60 3718 299 (by decide +kernel)) (Block.ok.add holds19_61 (Block.ok.part holds19_62 0 1140 (by decide +kernel))))
