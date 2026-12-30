module

public import PeakReview.Proofs.Edge16S110.Part00027

/-! Terminal root 16. The kernel checks every transition on 167,972 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_102 : Block.ok 16 data18_102 :=
  Block.pass (b := (Block.add (Block.part data19_135 1319 2702) (Block.part data19_136 0 2932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_135 1319 2702 (by decide +kernel)) (Block.ok.part holds19_136 0 2932 (by decide +kernel)))

theorem holds18_101 : Block.ok 16 data18_101 :=
  Block.pass (b := (Block.add (Block.part data19_133 3618 403) (Block.add data19_134 (Block.part data19_135 0 1319)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_133 3618 403 (by decide +kernel)) (Block.ok.add holds19_134 (Block.ok.part holds19_135 0 1319 (by decide +kernel))))

theorem holds18_100 : Block.ok 16 data18_100 :=
  Block.pass (b := (Block.add (Block.part data19_132 1820 2200) (Block.part data19_133 0 3618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_132 1820 2200 (by decide +kernel)) (Block.ok.part holds19_133 0 3618 (by decide +kernel)))

theorem holds18_99 : Block.ok 16 data18_99 :=
  Block.pass (b := (Block.add (Block.part data19_131 86 3935) (Block.part data19_132 0 1820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_131 86 3935 (by decide +kernel)) (Block.ok.part holds19_132 0 1820 (by decide +kernel)))

theorem holds18_98 : Block.ok 16 data18_98 :=
  Block.pass (b := (Block.add (Block.part data19_129 2379 1642) (Block.add data19_130 (Block.part data19_131 0 86)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_129 2379 1642 (by decide +kernel)) (Block.ok.add holds19_130 (Block.ok.part holds19_131 0 86 (by decide +kernel))))

theorem holds18_97 : Block.ok 16 data18_97 :=
  Block.pass (b := (Block.add (Block.part data19_128 577 3444) (Block.part data19_129 0 2379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_128 577 3444 (by decide +kernel)) (Block.ok.part holds19_129 0 2379 (by decide +kernel)))

theorem holds18_96 : Block.ok 16 data18_96 :=
  Block.pass (b := (Block.add (Block.part data19_126 2867 1154) (Block.add data19_127 (Block.part data19_128 0 577)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_126 2867 1154 (by decide +kernel)) (Block.ok.add holds19_127 (Block.ok.part holds19_128 0 577 (by decide +kernel))))

theorem holds18_95 : Block.ok 16 data18_95 :=
  Block.pass (b := (Block.add (Block.part data19_125 1183 2838) (Block.part data19_126 0 2867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_125 1183 2838 (by decide +kernel)) (Block.ok.part holds19_126 0 2867 (by decide +kernel)))

theorem holds18_94 : Block.ok 16 data18_94 :=
  Block.pass (b := (Block.add (Block.part data19_123 3435 586) (Block.add data19_124 (Block.part data19_125 0 1183)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_123 3435 586 (by decide +kernel)) (Block.ok.add holds19_124 (Block.ok.part holds19_125 0 1183 (by decide +kernel))))

theorem holds18_93 : Block.ok 16 data18_93 :=
  Block.pass (b := (Block.add (Block.part data19_122 1795 2226) (Block.part data19_123 0 3435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_122 1795 2226 (by decide +kernel)) (Block.ok.part holds19_123 0 3435 (by decide +kernel)))

theorem holds18_92 : Block.ok 16 data18_92 :=
  Block.pass (b := (Block.add (Block.part data19_121 137 3884) (Block.part data19_122 0 1795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_121 137 3884 (by decide +kernel)) (Block.ok.part holds19_122 0 1795 (by decide +kernel)))

theorem holds18_91 : Block.ok 16 data18_91 :=
  Block.pass (b := (Block.add (Block.part data19_119 2390 1631) (Block.add data19_120 (Block.part data19_121 0 137)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_119 2390 1631 (by decide +kernel)) (Block.ok.add holds19_120 (Block.ok.part holds19_121 0 137 (by decide +kernel))))

theorem holds18_90 : Block.ok 16 data18_90 :=
  Block.pass (b := (Block.add (Block.part data19_118 560 3461) (Block.part data19_119 0 2390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_118 560 3461 (by decide +kernel)) (Block.ok.part holds19_119 0 2390 (by decide +kernel)))

theorem holds18_89 : Block.ok 16 data18_89 :=
  Block.pass (b := (Block.add (Block.part data19_116 2903 1118) (Block.add data19_117 (Block.part data19_118 0 560)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_116 2903 1118 (by decide +kernel)) (Block.ok.add holds19_117 (Block.ok.part holds19_118 0 560 (by decide +kernel))))

theorem holds18_88 : Block.ok 16 data18_88 :=
  Block.pass (b := (Block.add (Block.part data19_115 1119 2902) (Block.part data19_116 0 2903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_115 1119 2902 (by decide +kernel)) (Block.ok.part holds19_116 0 2903 (by decide +kernel)))

theorem holds18_87 : Block.ok 16 data18_87 :=
  Block.pass (b := (Block.add (Block.part data19_113 3377 644) (Block.add data19_114 (Block.part data19_115 0 1119)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_113 3377 644 (by decide +kernel)) (Block.ok.add holds19_114 (Block.ok.part holds19_115 0 1119 (by decide +kernel))))

theorem holds18_86 : Block.ok 16 data18_86 :=
  Block.pass (b := (Block.add (Block.part data19_112 1647 2374) (Block.part data19_113 0 3377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_112 1647 2374 (by decide +kernel)) (Block.ok.part holds19_113 0 3377 (by decide +kernel)))

theorem holds18_85 : Block.ok 16 data18_85 :=
  Block.pass (b := (Block.add (Block.part data19_110 3898 122) (Block.add data19_111 (Block.part data19_112 0 1647)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_110 3898 122 (by decide +kernel)) (Block.ok.add holds19_111 (Block.ok.part holds19_112 0 1647 (by decide +kernel))))

theorem holds18_84 : Block.ok 16 data18_84 :=
  Block.pass (b := (Block.add (Block.part data19_109 2211 1810) (Block.part data19_110 0 3898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_109 2211 1810 (by decide +kernel)) (Block.ok.part holds19_110 0 3898 (by decide +kernel)))

theorem holds18_83 : Block.ok 16 data18_83 :=
  Block.pass (b := (Block.add (Block.part data19_108 360 3661) (Block.part data19_109 0 2211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_108 360 3661 (by decide +kernel)) (Block.ok.part holds19_109 0 2211 (by decide +kernel)))

theorem holds18_82 : Block.ok 16 data18_82 :=
  Block.pass (b := (Block.add (Block.part data19_106 2850 1171) (Block.add data19_107 (Block.part data19_108 0 360)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_106 2850 1171 (by decide +kernel)) (Block.ok.add holds19_107 (Block.ok.part holds19_108 0 360 (by decide +kernel))))

theorem holds18_81 : Block.ok 16 data18_81 :=
  Block.pass (b := (Block.add (Block.part data19_105 1251 2770) (Block.part data19_106 0 2850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_105 1251 2770 (by decide +kernel)) (Block.ok.part holds19_106 0 2850 (by decide +kernel)))

theorem holds18_80 : Block.ok 16 data18_80 :=
  Block.pass (b := (Block.add (Block.part data19_103 3688 333) (Block.add data19_104 (Block.part data19_105 0 1251)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_103 3688 333 (by decide +kernel)) (Block.ok.add holds19_104 (Block.ok.part holds19_105 0 1251 (by decide +kernel))))

theorem holds18_79 : Block.ok 16 data18_79 :=
  Block.pass (b := (Block.add (Block.part data19_102 2142 1879) (Block.part data19_103 0 3688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_102 2142 1879 (by decide +kernel)) (Block.ok.part holds19_103 0 3688 (by decide +kernel)))

theorem holds18_78 : Block.ok 16 data18_78 :=
  Block.pass (b := (Block.add (Block.part data19_101 448 3573) (Block.part data19_102 0 2142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_101 448 3573 (by decide +kernel)) (Block.ok.part holds19_102 0 2142 (by decide +kernel)))

theorem holds18_77 : Block.ok 16 data18_77 :=
  Block.pass (b := (Block.add (Block.part data19_99 2773 1248) (Block.add data19_100 (Block.part data19_101 0 448)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_99 2773 1248 (by decide +kernel)) (Block.ok.add holds19_100 (Block.ok.part holds19_101 0 448 (by decide +kernel))))

theorem holds18_76 : Block.ok 16 data18_76 :=
  Block.pass (b := (Block.add (Block.part data19_98 1154 2867) (Block.part data19_99 0 2773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_98 1154 2867 (by decide +kernel)) (Block.ok.part holds19_99 0 2773 (by decide +kernel)))

theorem holds18_75 : Block.ok 16 data18_75 :=
  Block.pass (b := (Block.add (Block.part data19_96 3559 462) (Block.add data19_97 (Block.part data19_98 0 1154)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_96 3559 462 (by decide +kernel)) (Block.ok.add holds19_97 (Block.ok.part holds19_98 0 1154 (by decide +kernel))))

theorem holds18_74 : Block.ok 16 data18_74 :=
  Block.pass (b := (Block.add (Block.part data19_95 1758 2263) (Block.part data19_96 0 3559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_95 1758 2263 (by decide +kernel)) (Block.ok.part holds19_96 0 3559 (by decide +kernel)))

theorem holds18_73 : Block.ok 16 data18_73 :=
  Block.pass (b := (Block.add (Block.part data19_94 225 3796) (Block.part data19_95 0 1758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_94 225 3796 (by decide +kernel)) (Block.ok.part holds19_95 0 1758 (by decide +kernel)))

theorem holds18_72 : Block.ok 16 data18_72 :=
  Block.pass (b := (Block.add (Block.part data19_92 2703 1318) (Block.add data19_93 (Block.part data19_94 0 225)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_92 2703 1318 (by decide +kernel)) (Block.ok.add holds19_93 (Block.ok.part holds19_94 0 225 (by decide +kernel))))

theorem holds18_71 : Block.ok 16 data18_71 :=
  Block.pass (b := (Block.add (Block.part data19_91 1126 2895) (Block.part data19_92 0 2703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_91 1126 2895 (by decide +kernel)) (Block.ok.part holds19_92 0 2703 (by decide +kernel)))

theorem holds18_70 : Block.ok 16 data18_70 :=
  Block.pass (b := (Block.add (Block.part data19_89 3520 501) (Block.add data19_90 (Block.part data19_91 0 1126)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_89 3520 501 (by decide +kernel)) (Block.ok.add holds19_90 (Block.ok.part holds19_91 0 1126 (by decide +kernel))))

theorem holds18_69 : Block.ok 16 data18_69 :=
  Block.pass (b := (Block.add (Block.part data19_88 2071 1949) (Block.part data19_89 0 3520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_88 2071 1949 (by decide +kernel)) (Block.ok.part holds19_89 0 3520 (by decide +kernel)))

theorem holds18_68 : Block.ok 16 data18_68 :=
  Block.pass (b := (Block.add (Block.part data19_87 500 3521) (Block.part data19_88 0 2071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_87 500 3521 (by decide +kernel)) (Block.ok.part holds19_88 0 2071 (by decide +kernel)))

theorem holds18_67 : Block.ok 16 data18_67 :=
  Block.pass (b := (Block.add (Block.part data19_85 2840 1181) (Block.add data19_86 (Block.part data19_87 0 500)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_85 2840 1181 (by decide +kernel)) (Block.ok.add holds19_86 (Block.ok.part holds19_87 0 500 (by decide +kernel))))

theorem holds18_66 : Block.ok 16 data18_66 :=
  Block.pass (b := (Block.add (Block.part data19_84 1253 2768) (Block.part data19_85 0 2840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_84 1253 2768 (by decide +kernel)) (Block.ok.part holds19_85 0 2840 (by decide +kernel)))

theorem holds18_65 : Block.ok 16 data18_65 :=
  Block.pass (b := (Block.add (Block.part data19_82 3752 269) (Block.add data19_83 (Block.part data19_84 0 1253)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_82 3752 269 (by decide +kernel)) (Block.ok.add holds19_83 (Block.ok.part holds19_84 0 1253 (by decide +kernel))))

theorem holds18_64 : Block.ok 16 data18_64 :=
  Block.pass (b := (Block.add (Block.part data19_81 2175 1846) (Block.part data19_82 0 3752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_81 2175 1846 (by decide +kernel)) (Block.ok.part holds19_82 0 3752 (by decide +kernel)))

theorem holds18_63 : Block.ok 16 data18_63 :=
  Block.pass (b := (Block.add (Block.part data19_80 628 3393) (Block.part data19_81 0 2175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_80 628 3393 (by decide +kernel)) (Block.ok.part holds19_81 0 2175 (by decide +kernel)))

theorem holds18_62 : Block.ok 16 data18_62 :=
  Block.pass (b := (Block.add (Block.part data19_78 3310 711) (Block.add data19_79 (Block.part data19_80 0 628)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_78 3310 711 (by decide +kernel)) (Block.ok.add holds19_79 (Block.ok.part holds19_80 0 628 (by decide +kernel))))

theorem holds18_61 : Block.ok 16 data18_61 :=
  Block.pass (b := (Block.add (Block.part data19_77 2004 2017) (Block.part data19_78 0 3310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_77 2004 2017 (by decide +kernel)) (Block.ok.part holds19_78 0 3310 (by decide +kernel)))
