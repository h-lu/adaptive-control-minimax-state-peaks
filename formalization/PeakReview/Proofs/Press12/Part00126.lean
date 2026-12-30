module

public import PeakReview.Proofs.Press12.Part00120

/-! Terminal root 12. The kernel checks every transition on 146,706 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds36_6 : Block.ok 12 data36_6 :=
  Block.pass (b := (Block.add (Block.part data37_6 2943 1153) (Block.part data37_7 0 3402))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_6 2943 1153 (by decide +kernel)) (Block.ok.part holds37_7 0 3402 (by decide +kernel)))

theorem holds36_5 : Block.ok 12 data36_5 :=
  Block.pass (b := (Block.add (Block.part data37_5 2398 1698) (Block.part data37_6 0 2943))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_5 2398 1698 (by decide +kernel)) (Block.ok.part holds37_6 0 2943 (by decide +kernel)))

theorem holds36_4 : Block.ok 12 data36_4 :=
  Block.pass (b := (Block.add (Block.part data37_4 1777 2319) (Block.part data37_5 0 2398))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_4 1777 2319 (by decide +kernel)) (Block.ok.part holds37_5 0 2398 (by decide +kernel)))

theorem holds36_3 : Block.ok 12 data36_3 :=
  Block.pass (b := (Block.add (Block.part data37_3 1265 2831) (Block.part data37_4 0 1777))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_3 1265 2831 (by decide +kernel)) (Block.ok.part holds37_4 0 1777 (by decide +kernel)))

theorem holds36_2 : Block.ok 12 data36_2 :=
  Block.pass (b := (Block.add (Block.part data37_2 859 3237) (Block.part data37_3 0 1265))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_2 859 3237 (by decide +kernel)) (Block.ok.part holds37_3 0 1265 (by decide +kernel)))

theorem holds36_1 : Block.ok 12 data36_1 :=
  Block.pass (b := (Block.add (Block.part data37_1 508 3588) (Block.part data37_2 0 859))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_1 508 3588 (by decide +kernel)) (Block.ok.part holds37_2 0 859 (by decide +kernel)))

theorem holds36_0 : Block.ok 12 data36_0 :=
  Block.pass (b := (Block.add data37_0 (Block.part data37_1 0 508))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds37_0 (Block.ok.part holds37_1 0 508 (by decide +kernel)))

theorem holds35_123 : Block.ok 12 data35_123 :=
  Block.pass (b := (Block.add (Block.part data36_136 3852 221) data36_137)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_136 3852 221 (by decide +kernel)) holds36_137)

theorem holds35_122 : Block.ok 12 data35_122 :=
  Block.pass (b := (Block.add (Block.part data36_135 3794 279) (Block.part data36_136 0 3852))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_135 3794 279 (by decide +kernel)) (Block.ok.part holds36_136 0 3852 (by decide +kernel)))

theorem holds35_121 : Block.ok 12 data35_121 :=
  Block.pass (b := (Block.add (Block.part data36_134 3672 401) (Block.part data36_135 0 3794))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_134 3672 401 (by decide +kernel)) (Block.ok.part holds36_135 0 3794 (by decide +kernel)))

theorem holds35_120 : Block.ok 12 data35_120 :=
  Block.pass (b := (Block.add (Block.part data36_133 3576 497) (Block.part data36_134 0 3672))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_133 3576 497 (by decide +kernel)) (Block.ok.part holds36_134 0 3672 (by decide +kernel)))

theorem holds35_119 : Block.ok 12 data35_119 :=
  Block.pass (b := (Block.add (Block.part data36_132 3325 748) (Block.part data36_133 0 3576))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_132 3325 748 (by decide +kernel)) (Block.ok.part holds36_133 0 3576 (by decide +kernel)))

theorem holds35_118 : Block.ok 12 data35_118 :=
  Block.pass (b := (Block.add (Block.part data36_131 3021 1052) (Block.part data36_132 0 3325))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_131 3021 1052 (by decide +kernel)) (Block.ok.part holds36_132 0 3325 (by decide +kernel)))

theorem holds35_117 : Block.ok 12 data35_117 :=
  Block.pass (b := (Block.add (Block.part data36_130 2641 1432) (Block.part data36_131 0 3021))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_130 2641 1432 (by decide +kernel)) (Block.ok.part holds36_131 0 3021 (by decide +kernel)))

theorem holds35_116 : Block.ok 12 data35_116 :=
  Block.pass (b := (Block.add (Block.part data36_129 2292 1781) (Block.part data36_130 0 2641))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_129 2292 1781 (by decide +kernel)) (Block.ok.part holds36_130 0 2641 (by decide +kernel)))

theorem holds35_115 : Block.ok 12 data35_115 :=
  Block.pass (b := (Block.add (Block.part data36_128 2024 2049) (Block.part data36_129 0 2292))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_128 2024 2049 (by decide +kernel)) (Block.ok.part holds36_129 0 2292 (by decide +kernel)))

theorem holds35_114 : Block.ok 12 data35_114 :=
  Block.pass (b := (Block.add (Block.part data36_127 1831 2242) (Block.part data36_128 0 2024))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_127 1831 2242 (by decide +kernel)) (Block.ok.part holds36_128 0 2024 (by decide +kernel)))

theorem holds35_113 : Block.ok 12 data35_113 :=
  Block.pass (b := (Block.add (Block.part data36_126 1650 2423) (Block.part data36_127 0 1831))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_126 1650 2423 (by decide +kernel)) (Block.ok.part holds36_127 0 1831 (by decide +kernel)))

theorem holds35_112 : Block.ok 12 data35_112 :=
  Block.pass (b := (Block.add (Block.part data36_125 1526 2547) (Block.part data36_126 0 1650))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_125 1526 2547 (by decide +kernel)) (Block.ok.part holds36_126 0 1650 (by decide +kernel)))

theorem holds35_111 : Block.ok 12 data35_111 :=
  Block.pass (b := (Block.add (Block.part data36_124 1425 2649) (Block.part data36_125 0 1526))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_124 1425 2649 (by decide +kernel)) (Block.ok.part holds36_125 0 1526 (by decide +kernel)))

theorem holds35_110 : Block.ok 12 data35_110 :=
  Block.pass (b := (Block.add (Block.part data36_123 1298 2775) (Block.part data36_124 0 1425))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_123 1298 2775 (by decide +kernel)) (Block.ok.part holds36_124 0 1425 (by decide +kernel)))

theorem holds35_109 : Block.ok 12 data35_109 :=
  Block.pass (b := (Block.add (Block.part data36_122 961 3112) (Block.part data36_123 0 1298))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_122 961 3112 (by decide +kernel)) (Block.ok.part holds36_123 0 1298 (by decide +kernel)))

theorem holds35_108 : Block.ok 12 data35_108 :=
  Block.pass (b := (Block.add (Block.part data36_121 733 3340) (Block.part data36_122 0 961))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_121 733 3340 (by decide +kernel)) (Block.ok.part holds36_122 0 961 (by decide +kernel)))

theorem holds35_107 : Block.ok 12 data35_107 :=
  Block.pass (b := (Block.add (Block.part data36_120 270 3803) (Block.part data36_121 0 733))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_120 270 3803 (by decide +kernel)) (Block.ok.part holds36_121 0 733 (by decide +kernel)))

theorem holds35_106 : Block.ok 12 data35_106 :=
  Block.pass (b := (Block.add (Block.part data36_118 3901 172) (Block.add data36_119 (Block.part data36_120 0 270)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_118 3901 172 (by decide +kernel)) (Block.ok.add holds36_119 (Block.ok.part holds36_120 0 270 (by decide +kernel))))

theorem holds35_105 : Block.ok 12 data35_105 :=
  Block.pass (b := (Block.add (Block.part data36_117 3392 681) (Block.part data36_118 0 3901))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_117 3392 681 (by decide +kernel)) (Block.ok.part holds36_118 0 3901 (by decide +kernel)))

theorem holds35_104 : Block.ok 12 data35_104 :=
  Block.pass (b := (Block.add (Block.part data36_116 2834 1239) (Block.part data36_117 0 3392))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_116 2834 1239 (by decide +kernel)) (Block.ok.part holds36_117 0 3392 (by decide +kernel)))

theorem holds35_103 : Block.ok 12 data35_103 :=
  Block.pass (b := (Block.add (Block.part data36_115 2393 1680) (Block.part data36_116 0 2834))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_115 2393 1680 (by decide +kernel)) (Block.ok.part holds36_116 0 2834 (by decide +kernel)))

theorem holds35_102 : Block.ok 12 data35_102 :=
  Block.pass (b := (Block.add (Block.part data36_114 1927 2146) (Block.part data36_115 0 2393))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_114 1927 2146 (by decide +kernel)) (Block.ok.part holds36_115 0 2393 (by decide +kernel)))

theorem holds35_101 : Block.ok 12 data35_101 :=
  Block.pass (b := (Block.add (Block.part data36_113 1406 2667) (Block.part data36_114 0 1927))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_113 1406 2667 (by decide +kernel)) (Block.ok.part holds36_114 0 1927 (by decide +kernel)))

theorem holds35_100 : Block.ok 12 data35_100 :=
  Block.pass (b := (Block.add (Block.part data36_112 933 3140) (Block.part data36_113 0 1406))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_112 933 3140 (by decide +kernel)) (Block.ok.part holds36_113 0 1406 (by decide +kernel)))

theorem holds35_99 : Block.ok 12 data35_99 :=
  Block.pass (b := (Block.add (Block.part data36_111 422 3651) (Block.part data36_112 0 933))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_111 422 3651 (by decide +kernel)) (Block.ok.part holds36_112 0 933 (by decide +kernel)))

theorem holds35_98 : Block.ok 12 data35_98 :=
  Block.pass (b := (Block.add (Block.part data36_110 42 4032) (Block.part data36_111 0 422))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_110 42 4032 (by decide +kernel)) (Block.ok.part holds36_111 0 422 (by decide +kernel)))

theorem holds35_97 : Block.ok 12 data35_97 :=
  Block.pass (b := (Block.add (Block.part data36_108 3831 242) (Block.add data36_109 (Block.part data36_110 0 42)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_108 3831 242 (by decide +kernel)) (Block.ok.add holds36_109 (Block.ok.part holds36_110 0 42 (by decide +kernel))))

theorem holds35_96 : Block.ok 12 data35_96 :=
  Block.pass (b := (Block.add (Block.part data36_107 3420 653) (Block.part data36_108 0 3831))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_107 3420 653 (by decide +kernel)) (Block.ok.part holds36_108 0 3831 (by decide +kernel)))

theorem holds35_95 : Block.ok 12 data35_95 :=
  Block.pass (b := (Block.add (Block.part data36_106 2963 1110) (Block.part data36_107 0 3420))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_106 2963 1110 (by decide +kernel)) (Block.ok.part holds36_107 0 3420 (by decide +kernel)))
