module

public import PeakReview.Proofs.Edge16S104.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,769 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S001.data0_11 1071 2670) (Block.part Edge16S104S001.data0_12 0 1638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S001.holds0_11 1071 2670 (by decide +kernel)) (Block.ok.part Edge16S104S001.holds0_12 0 1638 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S001.data0_10 358 3383) (Block.part Edge16S104S001.data0_11 0 1071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S001.holds0_10 358 3383 (by decide +kernel)) (Block.ok.part Edge16S104S001.holds0_11 0 1071 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S001.data0_8 3545 197) (Block.add Edge16S104S001.data0_9 (Block.part Edge16S104S001.data0_10 0 358)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S001.holds0_8 3545 197 (by decide +kernel)) (Block.ok.add Edge16S104S001.holds0_9 (Block.ok.part Edge16S104S001.holds0_10 0 358 (by decide +kernel))))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S001.data0_7 2833 908) (Block.part Edge16S104S001.data0_8 0 3545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S001.holds0_7 2833 908 (by decide +kernel)) (Block.ok.part Edge16S104S001.holds0_8 0 3545 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S001.data0_6 2289 1452) (Block.part Edge16S104S001.data0_7 0 2833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S001.holds0_6 2289 1452 (by decide +kernel)) (Block.ok.part Edge16S104S001.holds0_7 0 2833 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S001.data0_5 1773 1968) (Block.part Edge16S104S001.data0_6 0 2289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S001.holds0_5 1773 1968 (by decide +kernel)) (Block.ok.part Edge16S104S001.holds0_6 0 2289 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S001.data0_4 1244 2498) (Block.part Edge16S104S001.data0_5 0 1773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S001.holds0_4 1244 2498 (by decide +kernel)) (Block.ok.part Edge16S104S001.holds0_5 0 1773 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S001.data0_3 574 3167) (Block.part Edge16S104S001.data0_4 0 1244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S001.holds0_3 574 3167 (by decide +kernel)) (Block.ok.part Edge16S104S001.holds0_4 0 1244 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S001.data0_2 50 3691) (Block.part Edge16S104S001.data0_3 0 574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S001.holds0_2 50 3691 (by decide +kernel)) (Block.ok.part Edge16S104S001.holds0_3 0 574 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S001.data0_0 3142 599) (Block.add Edge16S104S001.data0_1 (Block.part Edge16S104S001.data0_2 0 50)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S001.holds0_0 3142 599 (by decide +kernel)) (Block.ok.add Edge16S104S001.holds0_1 (Block.ok.part Edge16S104S001.holds0_2 0 50 (by decide +kernel))))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S000.data0_12 2262 1480) (Block.part Edge16S104S001.data0_0 0 3142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S000.holds0_12 2262 1480 (by decide +kernel)) (Block.ok.part Edge16S104S001.holds0_0 0 3142 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S000.data0_11 1526 2215) (Block.part Edge16S104S000.data0_12 0 2262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S000.holds0_11 1526 2215 (by decide +kernel)) (Block.ok.part Edge16S104S000.holds0_12 0 2262 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S000.data0_10 731 3010) (Block.part Edge16S104S000.data0_11 0 1526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S000.holds0_10 731 3010 (by decide +kernel)) (Block.ok.part Edge16S104S000.holds0_11 0 1526 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S000.data0_9 196 3545) (Block.part Edge16S104S000.data0_10 0 731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S000.holds0_9 196 3545 (by decide +kernel)) (Block.ok.part Edge16S104S000.holds0_10 0 731 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S000.data0_7 3291 450) (Block.add Edge16S104S000.data0_8 (Block.part Edge16S104S000.data0_9 0 196)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S000.holds0_7 3291 450 (by decide +kernel)) (Block.ok.add Edge16S104S000.holds0_8 (Block.ok.part Edge16S104S000.holds0_9 0 196 (by decide +kernel))))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S000.data0_6 2584 1158) (Block.part Edge16S104S000.data0_7 0 3291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S000.holds0_6 2584 1158 (by decide +kernel)) (Block.ok.part Edge16S104S000.holds0_7 0 3291 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S000.data0_5 2007 1734) (Block.part Edge16S104S000.data0_6 0 2584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S000.holds0_5 2007 1734 (by decide +kernel)) (Block.ok.part Edge16S104S000.holds0_6 0 2584 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S000.data0_4 1524 2217) (Block.part Edge16S104S000.data0_5 0 2007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S000.holds0_4 1524 2217 (by decide +kernel)) (Block.ok.part Edge16S104S000.holds0_5 0 2007 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S000.data0_3 1081 2660) (Block.part Edge16S104S000.data0_4 0 1524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S000.holds0_3 1081 2660 (by decide +kernel)) (Block.ok.part Edge16S104S000.holds0_4 0 1524 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S000.data0_2 669 3072) (Block.part Edge16S104S000.data0_3 0 1081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S000.holds0_2 669 3072 (by decide +kernel)) (Block.ok.part Edge16S104S000.holds0_3 0 1081 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S000.data0_1 351 3390) (Block.part Edge16S104S000.data0_2 0 669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S000.holds0_1 351 3390 (by decide +kernel)) (Block.ok.part Edge16S104S000.holds0_2 0 669 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add Edge16S104S000.data0_0 (Block.part Edge16S104S000.data0_1 0 351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add Edge16S104S000.holds0_0 (Block.ok.part Edge16S104S000.holds0_1 0 351 (by decide +kernel)))

theorem holds18_109 : Block.ok 16 data18_109 :=
  Block.pass (b := (Block.add (Block.part data19_146 2275 1742) data19_147)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_146 2275 1742 (by decide +kernel)) holds19_147)

theorem holds18_108 : Block.ok 16 data18_108 :=
  Block.pass (b := (Block.add (Block.part data19_145 603 3414) (Block.part data19_146 0 2275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_145 603 3414 (by decide +kernel)) (Block.ok.part holds19_146 0 2275 (by decide +kernel)))

theorem holds18_107 : Block.ok 16 data18_107 :=
  Block.pass (b := (Block.add (Block.part data19_143 3032 985) (Block.add data19_144 (Block.part data19_145 0 603)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_143 3032 985 (by decide +kernel)) (Block.ok.add holds19_144 (Block.ok.part holds19_145 0 603 (by decide +kernel))))

theorem holds18_106 : Block.ok 16 data18_106 :=
  Block.pass (b := (Block.add (Block.part data19_142 1320 2697) (Block.part data19_143 0 3032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_142 1320 2697 (by decide +kernel)) (Block.ok.part holds19_143 0 3032 (by decide +kernel)))

theorem holds18_105 : Block.ok 16 data18_105 :=
  Block.pass (b := (Block.add (Block.part data19_140 3729 288) (Block.add data19_141 (Block.part data19_142 0 1320)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_140 3729 288 (by decide +kernel)) (Block.ok.add holds19_141 (Block.ok.part holds19_142 0 1320 (by decide +kernel))))

theorem holds18_104 : Block.ok 16 data18_104 :=
  Block.pass (b := (Block.add (Block.part data19_139 2035 1982) (Block.part data19_140 0 3729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_139 2035 1982 (by decide +kernel)) (Block.ok.part holds19_140 0 3729 (by decide +kernel)))

theorem holds18_103 : Block.ok 16 data18_103 :=
  Block.pass (b := (Block.add (Block.part data19_138 303 3713) (Block.part data19_139 0 2035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_138 303 3713 (by decide +kernel)) (Block.ok.part holds19_139 0 2035 (by decide +kernel)))

theorem holds18_102 : Block.ok 16 data18_102 :=
  Block.pass (b := (Block.add (Block.part data19_136 2511 1506) (Block.add data19_137 (Block.part data19_138 0 303)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_136 2511 1506 (by decide +kernel)) (Block.ok.add holds19_137 (Block.ok.part holds19_138 0 303 (by decide +kernel))))

theorem holds18_101 : Block.ok 16 data18_101 :=
  Block.pass (b := (Block.add (Block.part data19_135 706 3310) (Block.part data19_136 0 2511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_135 706 3310 (by decide +kernel)) (Block.ok.part holds19_136 0 2511 (by decide +kernel)))

theorem holds18_100 : Block.ok 16 data18_100 :=
  Block.pass (b := (Block.add (Block.part data19_133 3008 1009) (Block.add data19_134 (Block.part data19_135 0 706)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_133 3008 1009 (by decide +kernel)) (Block.ok.add holds19_134 (Block.ok.part holds19_135 0 706 (by decide +kernel))))

theorem holds18_99 : Block.ok 16 data18_99 :=
  Block.pass (b := (Block.add (Block.part data19_132 1340 2676) (Block.part data19_133 0 3008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_132 1340 2676 (by decide +kernel)) (Block.ok.part holds19_133 0 3008 (by decide +kernel)))

theorem holds18_98 : Block.ok 16 data18_98 :=
  Block.pass (b := (Block.add (Block.part data19_130 3701 316) (Block.add data19_131 (Block.part data19_132 0 1340)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_130 3701 316 (by decide +kernel)) (Block.ok.add holds19_131 (Block.ok.part holds19_132 0 1340 (by decide +kernel))))

theorem holds18_97 : Block.ok 16 data18_97 :=
  Block.pass (b := (Block.add (Block.part data19_129 2046 1970) (Block.part data19_130 0 3701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_129 2046 1970 (by decide +kernel)) (Block.ok.part holds19_130 0 3701 (by decide +kernel)))

theorem holds18_96 : Block.ok 16 data18_96 :=
  Block.pass (b := (Block.add (Block.part data19_128 357 3660) (Block.part data19_129 0 2046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_128 357 3660 (by decide +kernel)) (Block.ok.part holds19_129 0 2046 (by decide +kernel)))

theorem holds18_95 : Block.ok 16 data18_95 :=
  Block.pass (b := (Block.add (Block.part data19_126 2579 1438) (Block.add data19_127 (Block.part data19_128 0 357)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_126 2579 1438 (by decide +kernel)) (Block.ok.add holds19_127 (Block.ok.part holds19_128 0 357 (by decide +kernel))))

theorem holds18_94 : Block.ok 16 data18_94 :=
  Block.pass (b := (Block.add (Block.part data19_125 772 3244) (Block.part data19_126 0 2579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_125 772 3244 (by decide +kernel)) (Block.ok.part holds19_126 0 2579 (by decide +kernel)))

theorem holds18_93 : Block.ok 16 data18_93 :=
  Block.pass (b := (Block.add (Block.part data19_123 3159 858) (Block.add data19_124 (Block.part data19_125 0 772)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_123 3159 858 (by decide +kernel)) (Block.ok.add holds19_124 (Block.ok.part holds19_125 0 772 (by decide +kernel))))

theorem holds18_92 : Block.ok 16 data18_92 :=
  Block.pass (b := (Block.add (Block.part data19_122 1433 2583) (Block.part data19_123 0 3159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_122 1433 2583 (by decide +kernel)) (Block.ok.part holds19_123 0 3159 (by decide +kernel)))

theorem holds18_91 : Block.ok 16 data18_91 :=
  Block.pass (b := (Block.add (Block.part data19_120 3759 258) (Block.add data19_121 (Block.part data19_122 0 1433)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_120 3759 258 (by decide +kernel)) (Block.ok.add holds19_121 (Block.ok.part holds19_122 0 1433 (by decide +kernel))))

theorem holds18_90 : Block.ok 16 data18_90 :=
  Block.pass (b := (Block.add (Block.part data19_119 1906 2110) (Block.part data19_120 0 3759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_119 1906 2110 (by decide +kernel)) (Block.ok.part holds19_120 0 3759 (by decide +kernel)))
