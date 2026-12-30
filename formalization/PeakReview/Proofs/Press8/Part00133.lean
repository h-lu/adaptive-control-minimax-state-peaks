module

public import PeakReview.Proofs.Press8.Part00127

/-! Terminal root 8. The kernel checks every transition on 147,378 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds37_134 : Block.ok 8 data37_134 :=
  Block.pass (b := (Block.add (Block.part data38_135 3228 844) (Block.part data38_136 0 3412))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_135 3228 844 (by decide +kernel)) (Block.ok.part holds38_136 0 3412 (by decide +kernel)))

theorem holds37_133 : Block.ok 8 data37_133 :=
  Block.pass (b := (Block.add (Block.part data38_134 3089 984) (Block.part data38_135 0 3228))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_134 3089 984 (by decide +kernel)) (Block.ok.part holds38_135 0 3228 (by decide +kernel)))

theorem holds37_132 : Block.ok 8 data37_132 :=
  Block.pass (b := (Block.add (Block.part data38_133 3032 1041) (Block.part data38_134 0 3089))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_133 3032 1041 (by decide +kernel)) (Block.ok.part holds38_134 0 3089 (by decide +kernel)))

theorem holds37_131 : Block.ok 8 data37_131 :=
  Block.pass (b := (Block.add (Block.part data38_132 2958 1114) (Block.part data38_133 0 3032))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_132 2958 1114 (by decide +kernel)) (Block.ok.part holds38_133 0 3032 (by decide +kernel)))

theorem holds37_130 : Block.ok 8 data37_130 :=
  Block.pass (b := (Block.add (Block.part data38_131 2862 1211) (Block.part data38_132 0 2958))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_131 2862 1211 (by decide +kernel)) (Block.ok.part holds38_132 0 2958 (by decide +kernel)))

theorem holds37_129 : Block.ok 8 data37_129 :=
  Block.pass (b := (Block.add (Block.part data38_130 2615 1458) (Block.part data38_131 0 2862))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_130 2615 1458 (by decide +kernel)) (Block.ok.part holds38_131 0 2862 (by decide +kernel)))

theorem holds37_128 : Block.ok 8 data37_128 :=
  Block.pass (b := (Block.add (Block.part data38_129 2565 1507) (Block.part data38_130 0 2615))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_129 2565 1507 (by decide +kernel)) (Block.ok.part holds38_130 0 2615 (by decide +kernel)))

theorem holds37_127 : Block.ok 8 data37_127 :=
  Block.pass (b := (Block.add (Block.part data38_128 2464 1609) (Block.part data38_129 0 2565))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_128 2464 1609 (by decide +kernel)) (Block.ok.part holds38_129 0 2565 (by decide +kernel)))

theorem holds37_126 : Block.ok 8 data37_126 :=
  Block.pass (b := (Block.add (Block.part data38_127 2403 1669) (Block.part data38_128 0 2464))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_127 2403 1669 (by decide +kernel)) (Block.ok.part holds38_128 0 2464 (by decide +kernel)))

theorem holds37_125 : Block.ok 8 data37_125 :=
  Block.pass (b := (Block.add (Block.part data38_126 2393 1680) (Block.part data38_127 0 2403))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_126 2393 1680 (by decide +kernel)) (Block.ok.part holds38_127 0 2403 (by decide +kernel)))

theorem holds37_124 : Block.ok 8 data37_124 :=
  Block.pass (b := (Block.add (Block.part data38_125 2213 1860) (Block.part data38_126 0 2393))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_125 2213 1860 (by decide +kernel)) (Block.ok.part holds38_126 0 2393 (by decide +kernel)))

theorem holds37_123 : Block.ok 8 data37_123 :=
  Block.pass (b := (Block.add (Block.part data38_124 2024 2048) (Block.part data38_125 0 2213))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_124 2024 2048 (by decide +kernel)) (Block.ok.part holds38_125 0 2213 (by decide +kernel)))

theorem holds37_122 : Block.ok 8 data37_122 :=
  Block.pass (b := (Block.add (Block.part data38_123 1821 2252) (Block.part data38_124 0 2024))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_123 1821 2252 (by decide +kernel)) (Block.ok.part holds38_124 0 2024 (by decide +kernel)))

theorem holds37_121 : Block.ok 8 data37_121 :=
  Block.pass (b := (Block.add (Block.part data38_122 1822 2250) (Block.part data38_123 0 1821))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_122 1822 2250 (by decide +kernel)) (Block.ok.part holds38_123 0 1821 (by decide +kernel)))

theorem holds37_120 : Block.ok 8 data37_120 :=
  Block.pass (b := (Block.add (Block.part data38_121 1871 2202) (Block.part data38_122 0 1822))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_121 1871 2202 (by decide +kernel)) (Block.ok.part holds38_122 0 1822 (by decide +kernel)))

theorem holds37_119 : Block.ok 8 data37_119 :=
  Block.pass (b := (Block.add (Block.part data38_120 1870 2203) (Block.part data38_121 0 1871))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_120 1870 2203 (by decide +kernel)) (Block.ok.part holds38_121 0 1871 (by decide +kernel)))

theorem holds37_118 : Block.ok 8 data37_118 :=
  Block.pass (b := (Block.add (Block.part data38_119 1915 2157) (Block.part data38_120 0 1870))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_119 1915 2157 (by decide +kernel)) (Block.ok.part holds38_120 0 1870 (by decide +kernel)))

theorem holds37_117 : Block.ok 8 data37_117 :=
  Block.pass (b := (Block.add (Block.part data38_118 1811 2262) (Block.part data38_119 0 1915))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_118 1811 2262 (by decide +kernel)) (Block.ok.part holds38_119 0 1915 (by decide +kernel)))

theorem holds37_116 : Block.ok 8 data37_116 :=
  Block.pass (b := (Block.add (Block.part data38_117 1753 2319) (Block.part data38_118 0 1811))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_117 1753 2319 (by decide +kernel)) (Block.ok.part holds38_118 0 1811 (by decide +kernel)))

theorem holds37_115 : Block.ok 8 data37_115 :=
  Block.pass (b := (Block.add (Block.part data38_116 1749 2324) (Block.part data38_117 0 1753))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_116 1749 2324 (by decide +kernel)) (Block.ok.part holds38_117 0 1753 (by decide +kernel)))

theorem holds37_114 : Block.ok 8 data37_114 :=
  Block.pass (b := (Block.add (Block.part data38_115 1777 2296) (Block.part data38_116 0 1749))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_115 1777 2296 (by decide +kernel)) (Block.ok.part holds38_116 0 1749 (by decide +kernel)))

theorem holds37_113 : Block.ok 8 data37_113 :=
  Block.pass (b := (Block.add (Block.part data38_114 1754 2318) (Block.part data38_115 0 1777))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_114 1754 2318 (by decide +kernel)) (Block.ok.part holds38_115 0 1777 (by decide +kernel)))

theorem holds37_112 : Block.ok 8 data37_112 :=
  Block.pass (b := (Block.add (Block.part data38_113 1810 2263) (Block.part data38_114 0 1754))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_113 1810 2263 (by decide +kernel)) (Block.ok.part holds38_114 0 1754 (by decide +kernel)))

theorem holds37_111 : Block.ok 8 data37_111 :=
  Block.pass (b := (Block.add (Block.part data38_112 1717 2355) (Block.part data38_113 0 1810))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_112 1717 2355 (by decide +kernel)) (Block.ok.part holds38_113 0 1810 (by decide +kernel)))

theorem holds37_110 : Block.ok 8 data37_110 :=
  Block.pass (b := (Block.add (Block.part data38_111 1611 2462) (Block.part data38_112 0 1717))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_111 1611 2462 (by decide +kernel)) (Block.ok.part holds38_112 0 1717 (by decide +kernel)))

theorem holds37_109 : Block.ok 8 data37_109 :=
  Block.pass (b := (Block.add (Block.part data38_110 1458 2615) (Block.part data38_111 0 1611))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_110 1458 2615 (by decide +kernel)) (Block.ok.part holds38_111 0 1611 (by decide +kernel)))

theorem holds37_108 : Block.ok 8 data37_108 :=
  Block.pass (b := (Block.add (Block.part data38_109 1299 2773) (Block.part data38_110 0 1458))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_109 1299 2773 (by decide +kernel)) (Block.ok.part holds38_110 0 1458 (by decide +kernel)))

theorem holds37_107 : Block.ok 8 data37_107 :=
  Block.pass (b := (Block.add (Block.part data38_108 1305 2768) (Block.part data38_109 0 1299))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_108 1305 2768 (by decide +kernel)) (Block.ok.part holds38_109 0 1299 (by decide +kernel)))

theorem holds37_106 : Block.ok 8 data37_106 :=
  Block.pass (b := (Block.add (Block.part data38_107 1273 2799) (Block.part data38_108 0 1305))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_107 1273 2799 (by decide +kernel)) (Block.ok.part holds38_108 0 1305 (by decide +kernel)))

theorem holds37_105 : Block.ok 8 data37_105 :=
  Block.pass (b := (Block.add (Block.part data38_106 1236 2837) (Block.part data38_107 0 1273))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_106 1236 2837 (by decide +kernel)) (Block.ok.part holds38_107 0 1273 (by decide +kernel)))

theorem holds37_104 : Block.ok 8 data37_104 :=
  Block.pass (b := (Block.add (Block.part data38_105 1256 2817) (Block.part data38_106 0 1236))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_105 1256 2817 (by decide +kernel)) (Block.ok.part holds38_106 0 1236 (by decide +kernel)))

theorem holds37_103 : Block.ok 8 data37_103 :=
  Block.pass (b := (Block.add (Block.part data38_104 1157 2915) (Block.part data38_105 0 1256))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_104 1157 2915 (by decide +kernel)) (Block.ok.part holds38_105 0 1256 (by decide +kernel)))

theorem holds37_102 : Block.ok 8 data37_102 :=
  Block.pass (b := (Block.add (Block.part data38_103 1002 3071) (Block.part data38_104 0 1157))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_103 1002 3071 (by decide +kernel)) (Block.ok.part holds38_104 0 1157 (by decide +kernel)))

theorem holds37_101 : Block.ok 8 data37_101 :=
  Block.pass (b := (Block.add (Block.part data38_102 780 3293) (Block.part data38_103 0 1002))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_102 780 3293 (by decide +kernel)) (Block.ok.part holds38_103 0 1002 (by decide +kernel)))

theorem holds37_100 : Block.ok 8 data37_100 :=
  Block.pass (b := (Block.add (Block.part data38_101 649 3423) (Block.part data38_102 0 780))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_101 649 3423 (by decide +kernel)) (Block.ok.part holds38_102 0 780 (by decide +kernel)))

theorem holds37_99 : Block.ok 8 data37_99 :=
  Block.pass (b := (Block.add (Block.part data38_100 639 3434) (Block.part data38_101 0 649))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_100 639 3434 (by decide +kernel)) (Block.ok.part holds38_101 0 649 (by decide +kernel)))
