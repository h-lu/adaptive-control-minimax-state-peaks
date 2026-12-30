module

public import PeakReview.Proofs.Edge16S104.Part00041

/-! Terminal root 16. The kernel checks every transition on 168,748 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_6 726 3290) (Block.part data19_7 0 1805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 726 3290 (by decide +kernel)) (Block.ok.part holds19_7 0 1805 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 3716 301) (Block.add data19_5 (Block.part data19_6 0 726)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3716 301 (by decide +kernel)) (Block.ok.add holds19_5 (Block.ok.part holds19_6 0 726 (by decide +kernel))))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 2712 1304) (Block.part data19_4 0 3716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2712 1304 (by decide +kernel)) (Block.ok.part holds19_4 0 3716 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1756 2261) (Block.part data19_3 0 2712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1756 2261 (by decide +kernel)) (Block.ok.part holds19_3 0 2712 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 825 3192) (Block.part data19_2 0 1756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 825 3192 (by decide +kernel)) (Block.ok.part holds19_2 0 1756 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 825 (by decide +kernel)))

theorem holds17_80 : Block.ok 16 data17_80 :=
  Block.pass (b := (Block.add (Block.part data18_108 2249 1771) data18_109)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_108 2249 1771 (by decide +kernel)) holds18_109)

theorem holds17_79 : Block.ok 16 data17_79 :=
  Block.pass (b := (Block.add (Block.part data18_107 381 3639) (Block.part data18_108 0 2249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_107 381 3639 (by decide +kernel)) (Block.ok.part holds18_108 0 2249 (by decide +kernel)))

theorem holds17_78 : Block.ok 16 data17_78 :=
  Block.pass (b := (Block.add (Block.part data18_105 2452 1568) (Block.add data18_106 (Block.part data18_107 0 381)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_105 2452 1568 (by decide +kernel)) (Block.ok.add holds18_106 (Block.ok.part holds18_107 0 381 (by decide +kernel))))

theorem holds17_77 : Block.ok 16 data17_77 :=
  Block.pass (b := (Block.add (Block.part data18_104 775 3245) (Block.part data18_105 0 2452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_104 775 3245 (by decide +kernel)) (Block.ok.part holds18_105 0 2452 (by decide +kernel)))

theorem holds17_76 : Block.ok 16 data17_76 :=
  Block.pass (b := (Block.add (Block.part data18_102 2820 1200) (Block.add data18_103 (Block.part data18_104 0 775)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_102 2820 1200 (by decide +kernel)) (Block.ok.add holds18_103 (Block.ok.part holds18_104 0 775 (by decide +kernel))))

theorem holds17_75 : Block.ok 16 data17_75 :=
  Block.pass (b := (Block.add (Block.part data18_101 886 3134) (Block.part data18_102 0 2820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_101 886 3134 (by decide +kernel)) (Block.ok.part holds18_102 0 2820 (by decide +kernel)))

theorem holds17_74 : Block.ok 16 data17_74 :=
  Block.pass (b := (Block.add (Block.part data18_99 3037 983) (Block.add data18_100 (Block.part data18_101 0 886)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_99 3037 983 (by decide +kernel)) (Block.ok.add holds18_100 (Block.ok.part holds18_101 0 886 (by decide +kernel))))

theorem holds17_73 : Block.ok 16 data17_73 :=
  Block.pass (b := (Block.add (Block.part data18_98 1288 2733) (Block.part data18_99 0 3037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_98 1288 2733 (by decide +kernel)) (Block.ok.part holds18_99 0 3037 (by decide +kernel)))

theorem holds17_72 : Block.ok 16 data17_72 :=
  Block.pass (b := (Block.add (Block.part data18_96 3576 444) (Block.add data18_97 (Block.part data18_98 0 1288)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_96 3576 444 (by decide +kernel)) (Block.ok.add holds18_97 (Block.ok.part holds18_98 0 1288 (by decide +kernel))))

theorem holds17_71 : Block.ok 16 data17_71 :=
  Block.pass (b := (Block.add (Block.part data18_95 1765 2255) (Block.part data18_96 0 3576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_95 1765 2255 (by decide +kernel)) (Block.ok.part holds18_96 0 3576 (by decide +kernel)))

theorem holds17_70 : Block.ok 16 data17_70 :=
  Block.pass (b := (Block.add (Block.part data18_93 4001 19) (Block.add data18_94 (Block.part data18_95 0 1765)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_93 4001 19 (by decide +kernel)) (Block.ok.add holds18_94 (Block.ok.part holds18_95 0 1765 (by decide +kernel))))

theorem holds17_69 : Block.ok 16 data17_69 :=
  Block.pass (b := (Block.add (Block.part data18_92 2212 1808) (Block.part data18_93 0 4001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_92 2212 1808 (by decide +kernel)) (Block.ok.part holds18_93 0 4001 (by decide +kernel)))

theorem holds17_68 : Block.ok 16 data17_68 :=
  Block.pass (b := (Block.add (Block.part data18_91 234 3786) (Block.part data18_92 0 2212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_91 234 3786 (by decide +kernel)) (Block.ok.part holds18_92 0 2212 (by decide +kernel)))

theorem holds17_67 : Block.ok 16 data17_67 :=
  Block.pass (b := (Block.add (Block.part data18_89 2218 1802) (Block.add data18_90 (Block.part data18_91 0 234)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_89 2218 1802 (by decide +kernel)) (Block.ok.add holds18_90 (Block.ok.part holds18_91 0 234 (by decide +kernel))))

theorem holds17_66 : Block.ok 16 data17_66 :=
  Block.pass (b := (Block.add (Block.part data18_88 480 3540) (Block.part data18_89 0 2218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_88 480 3540 (by decide +kernel)) (Block.ok.part holds18_89 0 2218 (by decide +kernel)))

theorem holds17_65 : Block.ok 16 data17_65 :=
  Block.pass (b := (Block.add (Block.part data18_86 2719 1301) (Block.add data18_87 (Block.part data18_88 0 480)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_86 2719 1301 (by decide +kernel)) (Block.ok.add holds18_87 (Block.ok.part holds18_88 0 480 (by decide +kernel))))

theorem holds17_64 : Block.ok 16 data17_64 :=
  Block.pass (b := (Block.add (Block.part data18_85 995 3025) (Block.part data18_86 0 2719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_85 995 3025 (by decide +kernel)) (Block.ok.part holds18_86 0 2719 (by decide +kernel)))

theorem holds17_63 : Block.ok 16 data17_63 :=
  Block.pass (b := (Block.add (Block.part data18_83 3372 648) (Block.add data18_84 (Block.part data18_85 0 995)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_83 3372 648 (by decide +kernel)) (Block.ok.add holds18_84 (Block.ok.part holds18_85 0 995 (by decide +kernel))))

theorem holds17_62 : Block.ok 16 data17_62 :=
  Block.pass (b := (Block.add (Block.part data18_82 1580 2440) (Block.part data18_83 0 3372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_82 1580 2440 (by decide +kernel)) (Block.ok.part holds18_83 0 3372 (by decide +kernel)))

theorem holds17_61 : Block.ok 16 data17_61 :=
  Block.pass (b := (Block.add (Block.part data18_80 3907 113) (Block.add data18_81 (Block.part data18_82 0 1580)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_80 3907 113 (by decide +kernel)) (Block.ok.add holds18_81 (Block.ok.part holds18_82 0 1580 (by decide +kernel))))

theorem holds17_60 : Block.ok 16 data17_60 :=
  Block.pass (b := (Block.add (Block.part data18_79 2046 1974) (Block.part data18_80 0 3907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_79 2046 1974 (by decide +kernel)) (Block.ok.part holds18_80 0 3907 (by decide +kernel)))

theorem holds17_59 : Block.ok 16 data17_59 :=
  Block.pass (b := (Block.add (Block.part data18_78 213 3807) (Block.part data18_79 0 2046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_78 213 3807 (by decide +kernel)) (Block.ok.part holds18_79 0 2046 (by decide +kernel)))

theorem holds17_58 : Block.ok 16 data17_58 :=
  Block.pass (b := (Block.add (Block.part data18_76 2422 1599) (Block.add data18_77 (Block.part data18_78 0 213)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_76 2422 1599 (by decide +kernel)) (Block.ok.add holds18_77 (Block.ok.part holds18_78 0 213 (by decide +kernel))))

theorem holds17_57 : Block.ok 16 data17_57 :=
  Block.pass (b := (Block.add (Block.part data18_75 463 3557) (Block.part data18_76 0 2422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_75 463 3557 (by decide +kernel)) (Block.ok.part holds18_76 0 2422 (by decide +kernel)))

theorem holds17_56 : Block.ok 16 data17_56 :=
  Block.pass (b := (Block.add (Block.part data18_73 2777 1243) (Block.add data18_74 (Block.part data18_75 0 463)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_73 2777 1243 (by decide +kernel)) (Block.ok.add holds18_74 (Block.ok.part holds18_75 0 463 (by decide +kernel))))

theorem holds17_55 : Block.ok 16 data17_55 :=
  Block.pass (b := (Block.add (Block.part data18_72 1304 2716) (Block.part data18_73 0 2777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_72 1304 2716 (by decide +kernel)) (Block.ok.part holds18_73 0 2777 (by decide +kernel)))

theorem holds17_54 : Block.ok 16 data17_54 :=
  Block.pass (b := (Block.add (Block.part data18_70 3662 358) (Block.add data18_71 (Block.part data18_72 0 1304)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_70 3662 358 (by decide +kernel)) (Block.ok.add holds18_71 (Block.ok.part holds18_72 0 1304 (by decide +kernel))))

theorem holds17_53 : Block.ok 16 data17_53 :=
  Block.pass (b := (Block.add (Block.part data18_69 1913 2107) (Block.part data18_70 0 3662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_69 1913 2107 (by decide +kernel)) (Block.ok.part holds18_70 0 3662 (by decide +kernel)))

theorem holds17_52 : Block.ok 16 data17_52 :=
  Block.pass (b := (Block.add (Block.part data18_68 435 3585) (Block.part data18_69 0 1913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_68 435 3585 (by decide +kernel)) (Block.ok.part holds18_69 0 1913 (by decide +kernel)))

theorem holds17_51 : Block.ok 16 data17_51 :=
  Block.pass (b := (Block.add (Block.part data18_66 3037 983) (Block.add data18_67 (Block.part data18_68 0 435)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_66 3037 983 (by decide +kernel)) (Block.ok.add holds18_67 (Block.ok.part holds18_68 0 435 (by decide +kernel))))

theorem holds17_50 : Block.ok 16 data17_50 :=
  Block.pass (b := (Block.add (Block.part data18_65 1458 2563) (Block.part data18_66 0 3037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_65 1458 2563 (by decide +kernel)) (Block.ok.part holds18_66 0 3037 (by decide +kernel)))

theorem holds17_49 : Block.ok 16 data17_49 :=
  Block.pass (b := (Block.add (Block.part data18_63 3969 51) (Block.add data18_64 (Block.part data18_65 0 1458)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_63 3969 51 (by decide +kernel)) (Block.ok.add holds18_64 (Block.ok.part holds18_65 0 1458 (by decide +kernel))))

theorem holds17_48 : Block.ok 16 data17_48 :=
  Block.pass (b := (Block.add (Block.part data18_62 2673 1347) (Block.part data18_63 0 3969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_62 2673 1347 (by decide +kernel)) (Block.ok.part holds18_63 0 3969 (by decide +kernel)))

theorem holds17_47 : Block.ok 16 data17_47 :=
  Block.pass (b := (Block.add (Block.part data18_61 1091 2929) (Block.part data18_62 0 2673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_61 1091 2929 (by decide +kernel)) (Block.ok.part holds18_62 0 2673 (by decide +kernel)))

theorem holds17_46 : Block.ok 16 data17_46 :=
  Block.pass (b := (Block.add (Block.part data18_59 3504 516) (Block.add data18_60 (Block.part data18_61 0 1091)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_59 3504 516 (by decide +kernel)) (Block.ok.add holds18_60 (Block.ok.part holds18_61 0 1091 (by decide +kernel))))

theorem holds17_45 : Block.ok 16 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_58 1842 2178) (Block.part data18_59 0 3504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_58 1842 2178 (by decide +kernel)) (Block.ok.part holds18_59 0 3504 (by decide +kernel)))
