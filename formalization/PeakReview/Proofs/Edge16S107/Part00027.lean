module

public import PeakReview.Proofs.Edge16S107.Part00020

/-! Terminal root 16. The kernel checks every transition on 169,054 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S001.data0_1 2608 1196) (Block.part Edge16S107S001.data0_2 0 2846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S001.holds0_1 2608 1196 (by decide +kernel)) (Block.ok.part Edge16S107S001.holds0_2 0 2846 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S001.data0_0 2592 1212) (Block.part Edge16S107S001.data0_1 0 2608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S001.holds0_0 2592 1212 (by decide +kernel)) (Block.ok.part Edge16S107S001.holds0_1 0 2608 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S000.data0_12 2440 1365) (Block.part Edge16S107S001.data0_0 0 2592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S000.holds0_12 2440 1365 (by decide +kernel)) (Block.ok.part Edge16S107S001.holds0_0 0 2592 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S000.data0_11 2343 1461) (Block.part Edge16S107S000.data0_12 0 2440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S000.holds0_11 2343 1461 (by decide +kernel)) (Block.ok.part Edge16S107S000.holds0_12 0 2440 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S000.data0_10 2132 1673) (Block.part Edge16S107S000.data0_11 0 2343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S000.holds0_10 2132 1673 (by decide +kernel)) (Block.ok.part Edge16S107S000.holds0_11 0 2343 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S000.data0_9 1925 1879) (Block.part Edge16S107S000.data0_10 0 2132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S000.holds0_9 1925 1879 (by decide +kernel)) (Block.ok.part Edge16S107S000.holds0_10 0 2132 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S000.data0_8 1631 2174) (Block.part Edge16S107S000.data0_9 0 1925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S000.holds0_8 1631 2174 (by decide +kernel)) (Block.ok.part Edge16S107S000.holds0_9 0 1925 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S000.data0_7 1377 2427) (Block.part Edge16S107S000.data0_8 0 1631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S000.holds0_7 1377 2427 (by decide +kernel)) (Block.ok.part Edge16S107S000.holds0_8 0 1631 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S000.data0_6 1067 2738) (Block.part Edge16S107S000.data0_7 0 1377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S000.holds0_6 1067 2738 (by decide +kernel)) (Block.ok.part Edge16S107S000.holds0_7 0 1377 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S000.data0_5 794 3010) (Block.part Edge16S107S000.data0_6 0 1067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S000.holds0_5 794 3010 (by decide +kernel)) (Block.ok.part Edge16S107S000.holds0_6 0 1067 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S000.data0_4 592 3213) (Block.part Edge16S107S000.data0_5 0 794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S000.holds0_4 592 3213 (by decide +kernel)) (Block.ok.part Edge16S107S000.holds0_5 0 794 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S000.data0_3 535 3269) (Block.part Edge16S107S000.data0_4 0 592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S000.holds0_3 535 3269 (by decide +kernel)) (Block.ok.part Edge16S107S000.holds0_4 0 592 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S000.data0_2 354 3451) (Block.part Edge16S107S000.data0_3 0 535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S000.holds0_2 354 3451 (by decide +kernel)) (Block.ok.part Edge16S107S000.holds0_3 0 535 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S000.data0_1 160 3644) (Block.part Edge16S107S000.data0_2 0 354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S000.holds0_1 160 3644 (by decide +kernel)) (Block.ok.part Edge16S107S000.holds0_2 0 354 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.add Edge16S107S000.data0_0 (Block.part Edge16S107S000.data0_1 0 160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add Edge16S107S000.holds0_0 (Block.ok.part Edge16S107S000.holds0_1 0 160 (by decide +kernel)))

theorem holds19_119 : Block.ok 16 data19_119 :=
  Block.pass (b := (Block.add (Block.part data20_139 3879 139) data20_140)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_139 3879 139 (by decide +kernel)) holds20_140)

theorem holds19_118 : Block.ok 16 data19_118 :=
  Block.pass (b := (Block.add (Block.part data20_138 3707 312) (Block.part data20_139 0 3879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_138 3707 312 (by decide +kernel)) (Block.ok.part holds20_139 0 3879 (by decide +kernel)))

theorem holds19_117 : Block.ok 16 data19_117 :=
  Block.pass (b := (Block.add (Block.part data20_137 3416 602) (Block.part data20_138 0 3707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_137 3416 602 (by decide +kernel)) (Block.ok.part holds20_138 0 3707 (by decide +kernel)))

theorem holds19_116 : Block.ok 16 data19_116 :=
  Block.pass (b := (Block.add (Block.part data20_136 3181 837) (Block.part data20_137 0 3416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_136 3181 837 (by decide +kernel)) (Block.ok.part holds20_137 0 3416 (by decide +kernel)))

theorem holds19_115 : Block.ok 16 data19_115 :=
  Block.pass (b := (Block.add (Block.part data20_135 2903 1116) (Block.part data20_136 0 3181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_135 2903 1116 (by decide +kernel)) (Block.ok.part holds20_136 0 3181 (by decide +kernel)))

theorem holds19_114 : Block.ok 16 data19_114 :=
  Block.pass (b := (Block.add (Block.part data20_134 2526 1492) (Block.part data20_135 0 2903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_134 2526 1492 (by decide +kernel)) (Block.ok.part holds20_135 0 2903 (by decide +kernel)))

theorem holds19_113 : Block.ok 16 data19_113 :=
  Block.pass (b := (Block.add (Block.part data20_133 2213 1806) (Block.part data20_134 0 2526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_133 2213 1806 (by decide +kernel)) (Block.ok.part holds20_134 0 2526 (by decide +kernel)))

theorem holds19_112 : Block.ok 16 data19_112 :=
  Block.pass (b := (Block.add (Block.part data20_132 1888 2130) (Block.part data20_133 0 2213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_132 1888 2130 (by decide +kernel)) (Block.ok.part holds20_133 0 2213 (by decide +kernel)))

theorem holds19_111 : Block.ok 16 data19_111 :=
  Block.pass (b := (Block.add (Block.part data20_131 1615 2403) (Block.part data20_132 0 1888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_131 1615 2403 (by decide +kernel)) (Block.ok.part holds20_132 0 1888 (by decide +kernel)))

theorem holds19_110 : Block.ok 16 data19_110 :=
  Block.pass (b := (Block.add (Block.part data20_130 1311 2708) (Block.part data20_131 0 1615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_130 1311 2708 (by decide +kernel)) (Block.ok.part holds20_131 0 1615 (by decide +kernel)))

theorem holds19_109 : Block.ok 16 data19_109 :=
  Block.pass (b := (Block.add (Block.part data20_129 1109 2909) (Block.part data20_130 0 1311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_129 1109 2909 (by decide +kernel)) (Block.ok.part holds20_130 0 1311 (by decide +kernel)))

theorem holds19_108 : Block.ok 16 data19_108 :=
  Block.pass (b := (Block.add (Block.part data20_128 876 3142) (Block.part data20_129 0 1109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_128 876 3142 (by decide +kernel)) (Block.ok.part holds20_129 0 1109 (by decide +kernel)))

theorem holds19_107 : Block.ok 16 data19_107 :=
  Block.pass (b := (Block.add (Block.part data20_127 549 3470) (Block.part data20_128 0 876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_127 549 3470 (by decide +kernel)) (Block.ok.part holds20_128 0 876 (by decide +kernel)))

theorem holds19_106 : Block.ok 16 data19_106 :=
  Block.pass (b := (Block.add (Block.part data20_126 166 3852) (Block.part data20_127 0 549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_126 166 3852 (by decide +kernel)) (Block.ok.part holds20_127 0 549 (by decide +kernel)))

theorem holds19_105 : Block.ok 16 data19_105 :=
  Block.pass (b := (Block.add (Block.part data20_124 3817 201) (Block.add data20_125 (Block.part data20_126 0 166)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_124 3817 201 (by decide +kernel)) (Block.ok.add holds20_125 (Block.ok.part holds20_126 0 166 (by decide +kernel))))

theorem holds19_104 : Block.ok 16 data19_104 :=
  Block.pass (b := (Block.add (Block.part data20_123 3339 679) (Block.part data20_124 0 3817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_123 3339 679 (by decide +kernel)) (Block.ok.part holds20_124 0 3817 (by decide +kernel)))

theorem holds19_103 : Block.ok 16 data19_103 :=
  Block.pass (b := (Block.add (Block.part data20_122 2821 1198) (Block.part data20_123 0 3339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_122 2821 1198 (by decide +kernel)) (Block.ok.part holds20_123 0 3339 (by decide +kernel)))

theorem holds19_102 : Block.ok 16 data19_102 :=
  Block.pass (b := (Block.add (Block.part data20_121 2192 1826) (Block.part data20_122 0 2821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_121 2192 1826 (by decide +kernel)) (Block.ok.part holds20_122 0 2821 (by decide +kernel)))

theorem holds19_101 : Block.ok 16 data19_101 :=
  Block.pass (b := (Block.add (Block.part data20_120 1570 2448) (Block.part data20_121 0 2192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_120 1570 2448 (by decide +kernel)) (Block.ok.part holds20_121 0 2192 (by decide +kernel)))

theorem holds19_100 : Block.ok 16 data19_100 :=
  Block.pass (b := (Block.add (Block.part data20_119 913 3106) (Block.part data20_120 0 1570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_119 913 3106 (by decide +kernel)) (Block.ok.part holds20_120 0 1570 (by decide +kernel)))

theorem holds19_99 : Block.ok 16 data19_99 :=
  Block.pass (b := (Block.add (Block.part data20_118 298 3720) (Block.part data20_119 0 913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_118 298 3720 (by decide +kernel)) (Block.ok.part holds20_119 0 913 (by decide +kernel)))

theorem holds19_98 : Block.ok 16 data19_98 :=
  Block.pass (b := (Block.add (Block.part data20_116 3759 259) (Block.add data20_117 (Block.part data20_118 0 298)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_116 3759 259 (by decide +kernel)) (Block.ok.add holds20_117 (Block.ok.part holds20_118 0 298 (by decide +kernel))))

theorem holds19_97 : Block.ok 16 data19_97 :=
  Block.pass (b := (Block.add (Block.part data20_115 3035 983) (Block.part data20_116 0 3759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_115 3035 983 (by decide +kernel)) (Block.ok.part holds20_116 0 3759 (by decide +kernel)))

theorem holds19_96 : Block.ok 16 data19_96 :=
  Block.pass (b := (Block.add (Block.part data20_114 2415 1604) (Block.part data20_115 0 3035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_114 2415 1604 (by decide +kernel)) (Block.ok.part holds20_115 0 3035 (by decide +kernel)))

theorem holds19_95 : Block.ok 16 data19_95 :=
  Block.pass (b := (Block.add (Block.part data20_113 1673 2345) (Block.part data20_114 0 2415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_113 1673 2345 (by decide +kernel)) (Block.ok.part holds20_114 0 2415 (by decide +kernel)))

theorem holds19_94 : Block.ok 16 data19_94 :=
  Block.pass (b := (Block.add (Block.part data20_112 854 3164) (Block.part data20_113 0 1673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_112 854 3164 (by decide +kernel)) (Block.ok.part holds20_113 0 1673 (by decide +kernel)))

theorem holds19_93 : Block.ok 16 data19_93 :=
  Block.pass (b := (Block.add (Block.part data20_111 75 3944) (Block.part data20_112 0 854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_111 75 3944 (by decide +kernel)) (Block.ok.part holds20_112 0 854 (by decide +kernel)))
