module

public import PeakReview.Proofs.Press8.Part00073

/-! Terminal root 8. The kernel checks every transition on 147,308 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds40_3 : Block.ok 8 data40_3 :=
  Block.pass (b := (Block.part data41_2 709 2869)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_2 709 2869 (by decide +kernel))

theorem holds40_2 : Block.ok 8 data40_2 :=
  Block.pass (b := (Block.add (Block.part data41_1 1948 2131) (Block.part data41_2 0 709))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_1 1948 2131 (by decide +kernel)) (Block.ok.part holds41_2 0 709 (by decide +kernel)))

theorem holds40_1 : Block.ok 8 data40_1 :=
  Block.pass (b := (Block.add (Block.part data41_0 3095 984) (Block.part data41_1 0 1948))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_0 3095 984 (by decide +kernel)) (Block.ok.part holds41_1 0 1948 (by decide +kernel)))

theorem holds40_0 : Block.ok 8 data40_0 :=
  Block.pass (b := (Block.part data41_0 0 3095)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_0 0 3095 (by decide +kernel))

theorem holds39_140 : Block.ok 8 data39_140 :=
  Block.pass (b := (Block.part data40_121 656 3414)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_121 656 3414 (by decide +kernel))

theorem holds39_139 : Block.ok 8 data39_139 :=
  Block.pass (b := (Block.add (Block.part data40_120 1424 2645) (Block.part data40_121 0 656))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_120 1424 2645 (by decide +kernel)) (Block.ok.part holds40_121 0 656 (by decide +kernel)))

theorem holds39_138 : Block.ok 8 data39_138 :=
  Block.pass (b := (Block.add (Block.part data40_119 1995 2074) (Block.part data40_120 0 1424))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_119 1995 2074 (by decide +kernel)) (Block.ok.part holds40_120 0 1424 (by decide +kernel)))

theorem holds39_137 : Block.ok 8 data39_137 :=
  Block.pass (b := (Block.add (Block.part data40_118 2634 1435) (Block.part data40_119 0 1995))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_118 2634 1435 (by decide +kernel)) (Block.ok.part holds40_119 0 1995 (by decide +kernel)))

theorem holds39_136 : Block.ok 8 data39_136 :=
  Block.pass (b := (Block.add (Block.part data40_117 3189 880) (Block.part data40_118 0 2634))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_117 3189 880 (by decide +kernel)) (Block.ok.part holds40_118 0 2634 (by decide +kernel)))

theorem holds39_135 : Block.ok 8 data39_135 :=
  Block.pass (b := (Block.add (Block.part data40_116 3625 444) (Block.part data40_117 0 3189))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_116 3625 444 (by decide +kernel)) (Block.ok.part holds40_117 0 3189 (by decide +kernel)))

theorem holds39_134 : Block.ok 8 data39_134 :=
  Block.pass (b := (Block.add (Block.part data40_115 4054 15) (Block.part data40_116 0 3625))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_115 4054 15 (by decide +kernel)) (Block.ok.part holds40_116 0 3625 (by decide +kernel)))

theorem holds39_133 : Block.ok 8 data39_133 :=
  Block.pass (b := (Block.part data40_115 434 3620)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_115 434 3620 (by decide +kernel))

theorem holds39_132 : Block.ok 8 data39_132 :=
  Block.pass (b := (Block.add (Block.part data40_114 853 3217) (Block.part data40_115 0 434))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_114 853 3217 (by decide +kernel)) (Block.ok.part holds40_115 0 434 (by decide +kernel)))

theorem holds39_131 : Block.ok 8 data39_131 :=
  Block.pass (b := (Block.add (Block.part data40_113 1278 2791) (Block.part data40_114 0 853))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_113 1278 2791 (by decide +kernel)) (Block.ok.part holds40_114 0 853 (by decide +kernel)))

theorem holds39_130 : Block.ok 8 data39_130 :=
  Block.pass (b := (Block.add (Block.part data40_112 1664 2405) (Block.part data40_113 0 1278))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_112 1664 2405 (by decide +kernel)) (Block.ok.part holds40_113 0 1278 (by decide +kernel)))

theorem holds39_129 : Block.ok 8 data39_129 :=
  Block.pass (b := (Block.add (Block.part data40_111 2017 2052) (Block.part data40_112 0 1664))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_111 2017 2052 (by decide +kernel)) (Block.ok.part holds40_112 0 1664 (by decide +kernel)))

theorem holds39_128 : Block.ok 8 data39_128 :=
  Block.pass (b := (Block.add (Block.part data40_110 2315 1754) (Block.part data40_111 0 2017))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_110 2315 1754 (by decide +kernel)) (Block.ok.part holds40_111 0 2017 (by decide +kernel)))

theorem holds39_127 : Block.ok 8 data39_127 :=
  Block.pass (b := (Block.add (Block.part data40_109 2604 1465) (Block.part data40_110 0 2315))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_109 2604 1465 (by decide +kernel)) (Block.ok.part holds40_110 0 2315 (by decide +kernel)))

theorem holds39_126 : Block.ok 8 data39_126 :=
  Block.pass (b := (Block.add (Block.part data40_108 2922 1147) (Block.part data40_109 0 2604))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_108 2922 1147 (by decide +kernel)) (Block.ok.part holds40_109 0 2604 (by decide +kernel)))

theorem holds39_125 : Block.ok 8 data39_125 :=
  Block.pass (b := (Block.add (Block.part data40_107 3218 852) (Block.part data40_108 0 2922))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_107 3218 852 (by decide +kernel)) (Block.ok.part holds40_108 0 2922 (by decide +kernel)))

theorem holds39_124 : Block.ok 8 data39_124 :=
  Block.pass (b := (Block.add (Block.part data40_106 3529 540) (Block.part data40_107 0 3218))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_106 3529 540 (by decide +kernel)) (Block.ok.part holds40_107 0 3218 (by decide +kernel)))

theorem holds39_123 : Block.ok 8 data39_123 :=
  Block.pass (b := (Block.add (Block.part data40_105 3827 242) (Block.part data40_106 0 3529))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_105 3827 242 (by decide +kernel)) (Block.ok.part holds40_106 0 3529 (by decide +kernel)))

theorem holds39_122 : Block.ok 8 data39_122 :=
  Block.pass (b := (Block.part data40_105 288 3539)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_105 288 3539 (by decide +kernel))

theorem holds39_121 : Block.ok 8 data39_121 :=
  Block.pass (b := (Block.add (Block.part data40_104 541 3528) (Block.part data40_105 0 288))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_104 541 3528 (by decide +kernel)) (Block.ok.part holds40_105 0 288 (by decide +kernel)))

theorem holds39_120 : Block.ok 8 data39_120 :=
  Block.pass (b := (Block.add (Block.part data40_103 630 3439) (Block.part data40_104 0 541))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_103 630 3439 (by decide +kernel)) (Block.ok.part holds40_104 0 541 (by decide +kernel)))

theorem holds39_119 : Block.ok 8 data39_119 :=
  Block.pass (b := (Block.add (Block.part data40_102 756 3313) (Block.part data40_103 0 630))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_102 756 3313 (by decide +kernel)) (Block.ok.part holds40_103 0 630 (by decide +kernel)))

theorem holds39_118 : Block.ok 8 data39_118 :=
  Block.pass (b := (Block.add (Block.part data40_101 999 3070) (Block.part data40_102 0 756))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_101 999 3070 (by decide +kernel)) (Block.ok.part holds40_102 0 756 (by decide +kernel)))

theorem holds39_117 : Block.ok 8 data39_117 :=
  Block.pass (b := (Block.add (Block.part data40_100 1170 2900) (Block.part data40_101 0 999))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_100 1170 2900 (by decide +kernel)) (Block.ok.part holds40_101 0 999 (by decide +kernel)))

theorem holds39_116 : Block.ok 8 data39_116 :=
  Block.pass (b := (Block.add (Block.part data40_99 1393 2676) (Block.part data40_100 0 1170))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_99 1393 2676 (by decide +kernel)) (Block.ok.part holds40_100 0 1170 (by decide +kernel)))

theorem holds39_115 : Block.ok 8 data39_115 :=
  Block.pass (b := (Block.add (Block.part data40_98 1469 2600) (Block.part data40_99 0 1393))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_98 1469 2600 (by decide +kernel)) (Block.ok.part holds40_99 0 1393 (by decide +kernel)))

theorem holds39_114 : Block.ok 8 data39_114 :=
  Block.pass (b := (Block.add (Block.part data40_97 1465 2604) (Block.part data40_98 0 1469))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_97 1465 2604 (by decide +kernel)) (Block.ok.part holds40_98 0 1469 (by decide +kernel)))

theorem holds39_113 : Block.ok 8 data39_113 :=
  Block.pass (b := (Block.add (Block.part data40_96 1587 2482) (Block.part data40_97 0 1465))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_96 1587 2482 (by decide +kernel)) (Block.ok.part holds40_97 0 1465 (by decide +kernel)))

theorem holds39_112 : Block.ok 8 data39_112 :=
  Block.pass (b := (Block.add (Block.part data40_95 1689 2380) (Block.part data40_96 0 1587))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_95 1689 2380 (by decide +kernel)) (Block.ok.part holds40_96 0 1587 (by decide +kernel)))

theorem holds39_111 : Block.ok 8 data39_111 :=
  Block.pass (b := (Block.add (Block.part data40_94 1900 2169) (Block.part data40_95 0 1689))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_94 1900 2169 (by decide +kernel)) (Block.ok.part holds40_95 0 1689 (by decide +kernel)))

theorem holds39_110 : Block.ok 8 data39_110 :=
  Block.pass (b := (Block.add (Block.part data40_93 2022 2048) (Block.part data40_94 0 1900))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_93 2022 2048 (by decide +kernel)) (Block.ok.part holds40_94 0 1900 (by decide +kernel)))

theorem holds39_109 : Block.ok 8 data39_109 :=
  Block.pass (b := (Block.add (Block.part data40_92 2142 1927) (Block.part data40_93 0 2022))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_92 2142 1927 (by decide +kernel)) (Block.ok.part holds40_93 0 2022 (by decide +kernel)))
