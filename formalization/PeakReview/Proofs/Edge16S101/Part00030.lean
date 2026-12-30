module

public import PeakReview.Proofs.Edge16S101.Part00023

/-! Terminal root 16. The kernel checks every transition on 168,136 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S000.data0_5 2857 1113) (Block.part Edge16S101S000.data0_6 0 3536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S000.holds0_5 2857 1113 (by decide +kernel)) (Block.ok.part Edge16S101S000.holds0_6 0 3536 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S000.data0_4 2358 1612) (Block.part Edge16S101S000.data0_5 0 2857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S000.holds0_4 2358 1612 (by decide +kernel)) (Block.ok.part Edge16S101S000.holds0_5 0 2857 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S000.data0_3 1768 2202) (Block.part Edge16S101S000.data0_4 0 2358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S000.holds0_3 1768 2202 (by decide +kernel)) (Block.ok.part Edge16S101S000.holds0_4 0 2358 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S000.data0_2 1163 2807) (Block.part Edge16S101S000.data0_3 0 1768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S000.holds0_2 1163 2807 (by decide +kernel)) (Block.ok.part Edge16S101S000.holds0_3 0 1768 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S000.data0_1 594 3376) (Block.part Edge16S101S000.data0_2 0 1163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S000.holds0_1 594 3376 (by decide +kernel)) (Block.ok.part Edge16S101S000.holds0_2 0 1163 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add Edge16S101S000.data0_0 (Block.part Edge16S101S000.data0_1 0 594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add Edge16S101S000.holds0_0 (Block.ok.part Edge16S101S000.holds0_1 0 594 (by decide +kernel)))

theorem holds18_114 : Block.ok 16 data18_114 :=
  Block.pass (b := (Block.add (Block.part data19_148 3120 911) data19_149)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_148 3120 911 (by decide +kernel)) holds19_149)

theorem holds18_113 : Block.ok 16 data18_113 :=
  Block.pass (b := (Block.add (Block.part data19_147 2078 1953) (Block.part data19_148 0 3120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_147 2078 1953 (by decide +kernel)) (Block.ok.part holds19_148 0 3120 (by decide +kernel)))

theorem holds18_112 : Block.ok 16 data18_112 :=
  Block.pass (b := (Block.add (Block.part data19_146 1035 2996) (Block.part data19_147 0 2078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_146 1035 2996 (by decide +kernel)) (Block.ok.part holds19_147 0 2078 (by decide +kernel)))

theorem holds18_111 : Block.ok 16 data18_111 :=
  Block.pass (b := (Block.add (Block.part data19_144 4007 24) (Block.add data19_145 (Block.part data19_146 0 1035)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_144 4007 24 (by decide +kernel)) (Block.ok.add holds19_145 (Block.ok.part holds19_146 0 1035 (by decide +kernel))))

theorem holds18_110 : Block.ok 16 data18_110 :=
  Block.pass (b := (Block.add (Block.part data19_143 3089 942) (Block.part data19_144 0 4007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_143 3089 942 (by decide +kernel)) (Block.ok.part holds19_144 0 4007 (by decide +kernel)))

theorem holds18_109 : Block.ok 16 data18_109 :=
  Block.pass (b := (Block.add (Block.part data19_142 2027 2004) (Block.part data19_143 0 3089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_142 2027 2004 (by decide +kernel)) (Block.ok.part holds19_143 0 3089 (by decide +kernel)))

theorem holds18_108 : Block.ok 16 data18_108 :=
  Block.pass (b := (Block.add (Block.part data19_141 912 3119) (Block.part data19_142 0 2027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_141 912 3119 (by decide +kernel)) (Block.ok.part holds19_142 0 2027 (by decide +kernel)))

theorem holds18_107 : Block.ok 16 data18_107 :=
  Block.pass (b := (Block.add (Block.part data19_139 3915 116) (Block.add data19_140 (Block.part data19_141 0 912)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_139 3915 116 (by decide +kernel)) (Block.ok.add holds19_140 (Block.ok.part holds19_141 0 912 (by decide +kernel))))

theorem holds18_106 : Block.ok 16 data18_106 :=
  Block.pass (b := (Block.add (Block.part data19_138 2817 1214) (Block.part data19_139 0 3915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_138 2817 1214 (by decide +kernel)) (Block.ok.part holds19_139 0 3915 (by decide +kernel)))

theorem holds18_105 : Block.ok 16 data18_105 :=
  Block.pass (b := (Block.add (Block.part data19_137 1754 2277) (Block.part data19_138 0 2817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_137 1754 2277 (by decide +kernel)) (Block.ok.part holds19_138 0 2817 (by decide +kernel)))

theorem holds18_104 : Block.ok 16 data18_104 :=
  Block.pass (b := (Block.add (Block.part data19_136 619 3412) (Block.part data19_137 0 1754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_136 619 3412 (by decide +kernel)) (Block.ok.part holds19_137 0 1754 (by decide +kernel)))

theorem holds18_103 : Block.ok 16 data18_103 :=
  Block.pass (b := (Block.add (Block.part data19_134 3633 398) (Block.add data19_135 (Block.part data19_136 0 619)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_134 3633 398 (by decide +kernel)) (Block.ok.add holds19_135 (Block.ok.part holds19_136 0 619 (by decide +kernel))))

theorem holds18_102 : Block.ok 16 data18_102 :=
  Block.pass (b := (Block.add (Block.part data19_133 2361 1670) (Block.part data19_134 0 3633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_133 2361 1670 (by decide +kernel)) (Block.ok.part holds19_134 0 3633 (by decide +kernel)))

theorem holds18_101 : Block.ok 16 data18_101 :=
  Block.pass (b := (Block.add (Block.part data19_132 1117 2914) (Block.part data19_133 0 2361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_132 1117 2914 (by decide +kernel)) (Block.ok.part holds19_133 0 2361 (by decide +kernel)))

theorem holds18_100 : Block.ok 16 data18_100 :=
  Block.pass (b := (Block.add (Block.part data19_130 4010 21) (Block.add data19_131 (Block.part data19_132 0 1117)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_130 4010 21 (by decide +kernel)) (Block.ok.add holds19_131 (Block.ok.part holds19_132 0 1117 (by decide +kernel))))

theorem holds18_99 : Block.ok 16 data18_99 :=
  Block.pass (b := (Block.add (Block.part data19_129 2886 1145) (Block.part data19_130 0 4010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_129 2886 1145 (by decide +kernel)) (Block.ok.part holds19_130 0 4010 (by decide +kernel)))

theorem holds18_98 : Block.ok 16 data18_98 :=
  Block.pass (b := (Block.add (Block.part data19_128 1664 2367) (Block.part data19_129 0 2886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_128 1664 2367 (by decide +kernel)) (Block.ok.part holds19_129 0 2886 (by decide +kernel)))

theorem holds18_97 : Block.ok 16 data18_97 :=
  Block.pass (b := (Block.add (Block.part data19_127 512 3519) (Block.part data19_128 0 1664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_127 512 3519 (by decide +kernel)) (Block.ok.part holds19_128 0 1664 (by decide +kernel)))

theorem holds18_96 : Block.ok 16 data18_96 :=
  Block.pass (b := (Block.add (Block.part data19_125 3346 685) (Block.add data19_126 (Block.part data19_127 0 512)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_125 3346 685 (by decide +kernel)) (Block.ok.add holds19_126 (Block.ok.part holds19_127 0 512 (by decide +kernel))))

theorem holds18_95 : Block.ok 16 data18_95 :=
  Block.pass (b := (Block.add (Block.part data19_124 2191 1840) (Block.part data19_125 0 3346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_124 2191 1840 (by decide +kernel)) (Block.ok.part holds19_125 0 3346 (by decide +kernel)))

theorem holds18_94 : Block.ok 16 data18_94 :=
  Block.pass (b := (Block.add (Block.part data19_123 875 3156) (Block.part data19_124 0 2191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_123 875 3156 (by decide +kernel)) (Block.ok.part holds19_124 0 2191 (by decide +kernel)))

theorem holds18_93 : Block.ok 16 data18_93 :=
  Block.pass (b := (Block.add (Block.part data19_121 3648 383) (Block.add data19_122 (Block.part data19_123 0 875)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_121 3648 383 (by decide +kernel)) (Block.ok.add holds19_122 (Block.ok.part holds19_123 0 875 (by decide +kernel))))

theorem holds18_92 : Block.ok 16 data18_92 :=
  Block.pass (b := (Block.add (Block.part data19_120 2438 1592) (Block.part data19_121 0 3648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_120 2438 1592 (by decide +kernel)) (Block.ok.part holds19_121 0 3648 (by decide +kernel)))

theorem holds18_91 : Block.ok 16 data18_91 :=
  Block.pass (b := (Block.add (Block.part data19_119 1185 2846) (Block.part data19_120 0 2438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_119 1185 2846 (by decide +kernel)) (Block.ok.part holds19_120 0 2438 (by decide +kernel)))

theorem holds18_90 : Block.ok 16 data18_90 :=
  Block.pass (b := (Block.add (Block.part data19_117 3957 74) (Block.add data19_118 (Block.part data19_119 0 1185)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_117 3957 74 (by decide +kernel)) (Block.ok.add holds19_118 (Block.ok.part holds19_119 0 1185 (by decide +kernel))))

theorem holds18_89 : Block.ok 16 data18_89 :=
  Block.pass (b := (Block.add (Block.part data19_116 2607 1424) (Block.part data19_117 0 3957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_116 2607 1424 (by decide +kernel)) (Block.ok.part holds19_117 0 3957 (by decide +kernel)))

theorem holds18_88 : Block.ok 16 data18_88 :=
  Block.pass (b := (Block.add (Block.part data19_115 1424 2607) (Block.part data19_116 0 2607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_115 1424 2607 (by decide +kernel)) (Block.ok.part holds19_116 0 2607 (by decide +kernel)))

theorem holds18_87 : Block.ok 16 data18_87 :=
  Block.pass (b := (Block.add (Block.part data19_114 237 3794) (Block.part data19_115 0 1424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_114 237 3794 (by decide +kernel)) (Block.ok.part holds19_115 0 1424 (by decide +kernel)))

theorem holds18_86 : Block.ok 16 data18_86 :=
  Block.pass (b := (Block.add (Block.part data19_112 2987 1044) (Block.add data19_113 (Block.part data19_114 0 237)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_112 2987 1044 (by decide +kernel)) (Block.ok.add holds19_113 (Block.ok.part holds19_114 0 237 (by decide +kernel))))

theorem holds18_85 : Block.ok 16 data18_85 :=
  Block.pass (b := (Block.add (Block.part data19_111 1750 2281) (Block.part data19_112 0 2987))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_111 1750 2281 (by decide +kernel)) (Block.ok.part holds19_112 0 2987 (by decide +kernel)))

theorem holds18_84 : Block.ok 16 data18_84 :=
  Block.pass (b := (Block.add (Block.part data19_110 525 3506) (Block.part data19_111 0 1750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_110 525 3506 (by decide +kernel)) (Block.ok.part holds19_111 0 1750 (by decide +kernel)))

theorem holds18_83 : Block.ok 16 data18_83 :=
  Block.pass (b := (Block.add (Block.part data19_108 3543 488) (Block.add data19_109 (Block.part data19_110 0 525)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_108 3543 488 (by decide +kernel)) (Block.ok.add holds19_109 (Block.ok.part holds19_110 0 525 (by decide +kernel))))

theorem holds18_82 : Block.ok 16 data18_82 :=
  Block.pass (b := (Block.add (Block.part data19_107 2499 1532) (Block.part data19_108 0 3543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_107 2499 1532 (by decide +kernel)) (Block.ok.part holds19_108 0 3543 (by decide +kernel)))

theorem holds18_81 : Block.ok 16 data18_81 :=
  Block.pass (b := (Block.add (Block.part data19_106 1332 2699) (Block.part data19_107 0 2499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_106 1332 2699 (by decide +kernel)) (Block.ok.part holds19_107 0 2499 (by decide +kernel)))

theorem holds18_80 : Block.ok 16 data18_80 :=
  Block.pass (b := (Block.add (Block.part data19_105 228 3802) (Block.part data19_106 0 1332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_105 228 3802 (by decide +kernel)) (Block.ok.part holds19_106 0 1332 (by decide +kernel)))

theorem holds18_79 : Block.ok 16 data18_79 :=
  Block.pass (b := (Block.add (Block.part data19_103 3161 870) (Block.add data19_104 (Block.part data19_105 0 228)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_103 3161 870 (by decide +kernel)) (Block.ok.add holds19_104 (Block.ok.part holds19_105 0 228 (by decide +kernel))))
