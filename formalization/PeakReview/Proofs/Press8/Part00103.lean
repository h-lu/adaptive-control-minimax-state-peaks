module

public import PeakReview.Proofs.Press8.Part00097

/-! Terminal root 8. The kernel checks every transition on 146,636 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds39_0 : Block.ok 8 data39_0 :=
  Block.pass (b := (Block.part data40_0 0 3006)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_0 0 3006 (by decide +kernel))

theorem holds38_157 : Block.ok 8 data38_157 :=
  Block.pass (b := (Block.part data39_140 781 3314)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_140 781 3314 (by decide +kernel))

theorem holds38_156 : Block.ok 8 data38_156 :=
  Block.pass (b := (Block.add (Block.part data39_139 1266 2829) (Block.part data39_140 0 781))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_139 1266 2829 (by decide +kernel)) (Block.ok.part holds39_140 0 781 (by decide +kernel)))

theorem holds38_155 : Block.ok 8 data38_155 :=
  Block.pass (b := (Block.add (Block.part data39_138 1704 2391) (Block.part data39_139 0 1266))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_138 1704 2391 (by decide +kernel)) (Block.ok.part holds39_139 0 1266 (by decide +kernel)))

theorem holds38_154 : Block.ok 8 data38_154 :=
  Block.pass (b := (Block.add (Block.part data39_137 2171 1923) (Block.part data39_138 0 1704))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_137 2171 1923 (by decide +kernel)) (Block.ok.part holds39_138 0 1704 (by decide +kernel)))

theorem holds38_153 : Block.ok 8 data38_153 :=
  Block.pass (b := (Block.add (Block.part data39_136 2681 1414) (Block.part data39_137 0 2171))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_136 2681 1414 (by decide +kernel)) (Block.ok.part holds39_137 0 2171 (by decide +kernel)))

theorem holds38_152 : Block.ok 8 data38_152 :=
  Block.pass (b := (Block.add (Block.part data39_135 2959 1136) (Block.part data39_136 0 2681))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_135 2959 1136 (by decide +kernel)) (Block.ok.part holds39_136 0 2681 (by decide +kernel)))

theorem holds38_151 : Block.ok 8 data38_151 :=
  Block.pass (b := (Block.add (Block.part data39_134 3304 791) (Block.part data39_135 0 2959))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_134 3304 791 (by decide +kernel)) (Block.ok.part holds39_135 0 2959 (by decide +kernel)))

theorem holds38_150 : Block.ok 8 data38_150 :=
  Block.pass (b := (Block.add (Block.part data39_133 3660 434) (Block.part data39_134 0 3304))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_133 3660 434 (by decide +kernel)) (Block.ok.part holds39_134 0 3304 (by decide +kernel)))

theorem holds38_149 : Block.ok 8 data38_149 :=
  Block.pass (b := (Block.add (Block.part data39_132 3927 168) (Block.part data39_133 0 3660))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_132 3927 168 (by decide +kernel)) (Block.ok.part holds39_133 0 3660 (by decide +kernel)))

theorem holds38_148 : Block.ok 8 data38_148 :=
  Block.pass (b := (Block.part data39_132 197 3730)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_132 197 3730 (by decide +kernel))

theorem holds38_147 : Block.ok 8 data38_147 :=
  Block.pass (b := (Block.add (Block.part data39_131 546 3549) (Block.part data39_132 0 197))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_131 546 3549 (by decide +kernel)) (Block.ok.part holds39_132 0 197 (by decide +kernel)))

theorem holds38_146 : Block.ok 8 data38_146 :=
  Block.pass (b := (Block.add (Block.part data39_130 967 3128) (Block.part data39_131 0 546))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_130 967 3128 (by decide +kernel)) (Block.ok.part holds39_131 0 546 (by decide +kernel)))

theorem holds38_145 : Block.ok 8 data38_145 :=
  Block.pass (b := (Block.add (Block.part data39_129 1260 2834) (Block.part data39_130 0 967))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_129 1260 2834 (by decide +kernel)) (Block.ok.part holds39_130 0 967 (by decide +kernel)))

theorem holds38_144 : Block.ok 8 data38_144 :=
  Block.pass (b := (Block.add (Block.part data39_128 1549 2546) (Block.part data39_129 0 1260))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_128 1549 2546 (by decide +kernel)) (Block.ok.part holds39_129 0 1260 (by decide +kernel)))

theorem holds38_143 : Block.ok 8 data38_143 :=
  Block.pass (b := (Block.add (Block.part data39_127 1897 2198) (Block.part data39_128 0 1549))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_127 1897 2198 (by decide +kernel)) (Block.ok.part holds39_128 0 1549 (by decide +kernel)))

theorem holds38_142 : Block.ok 8 data38_142 :=
  Block.pass (b := (Block.add (Block.part data39_126 2256 1839) (Block.part data39_127 0 1897))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_126 2256 1839 (by decide +kernel)) (Block.ok.part holds39_127 0 1897 (by decide +kernel)))

theorem holds38_141 : Block.ok 8 data38_141 :=
  Block.pass (b := (Block.add (Block.part data39_125 2670 1424) (Block.part data39_126 0 2256))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_125 2670 1424 (by decide +kernel)) (Block.ok.part holds39_126 0 2256 (by decide +kernel)))

theorem holds38_140 : Block.ok 8 data38_140 :=
  Block.pass (b := (Block.add (Block.part data39_124 2868 1227) (Block.part data39_125 0 2670))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_124 2868 1227 (by decide +kernel)) (Block.ok.part holds39_125 0 2670 (by decide +kernel)))

theorem holds38_139 : Block.ok 8 data38_139 :=
  Block.pass (b := (Block.add (Block.part data39_123 3051 1044) (Block.part data39_124 0 2868))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_123 3051 1044 (by decide +kernel)) (Block.ok.part holds39_124 0 2868 (by decide +kernel)))

theorem holds38_138 : Block.ok 8 data38_138 :=
  Block.pass (b := (Block.add (Block.part data39_122 3393 702) (Block.part data39_123 0 3051))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_122 3393 702 (by decide +kernel)) (Block.ok.part holds39_123 0 3051 (by decide +kernel)))

theorem holds38_137 : Block.ok 8 data38_137 :=
  Block.pass (b := (Block.add (Block.part data39_121 3645 449) (Block.part data39_122 0 3393))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_121 3645 449 (by decide +kernel)) (Block.ok.part holds39_122 0 3393 (by decide +kernel)))

theorem holds38_136 : Block.ok 8 data38_136 :=
  Block.pass (b := (Block.add (Block.part data39_120 3877 218) (Block.part data39_121 0 3645))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_120 3877 218 (by decide +kernel)) (Block.ok.part holds39_121 0 3645 (by decide +kernel)))

theorem holds38_135 : Block.ok 8 data38_135 :=
  Block.pass (b := (Block.part data39_120 82 3795)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_120 82 3795 (by decide +kernel))

theorem holds38_134 : Block.ok 8 data38_134 :=
  Block.pass (b := (Block.add (Block.part data39_119 311 3784) (Block.part data39_120 0 82))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_119 311 3784 (by decide +kernel)) (Block.ok.part holds39_120 0 82 (by decide +kernel)))

theorem holds38_133 : Block.ok 8 data38_133 :=
  Block.pass (b := (Block.add (Block.part data39_118 491 3604) (Block.part data39_119 0 311))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_118 491 3604 (by decide +kernel)) (Block.ok.part holds39_119 0 311 (by decide +kernel)))

theorem holds38_132 : Block.ok 8 data38_132 :=
  Block.pass (b := (Block.add (Block.part data39_117 616 3478) (Block.part data39_118 0 491))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_117 616 3478 (by decide +kernel)) (Block.ok.part holds39_118 0 491 (by decide +kernel)))

theorem holds38_131 : Block.ok 8 data38_131 :=
  Block.pass (b := (Block.add (Block.part data39_116 875 3220) (Block.part data39_117 0 616))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_116 875 3220 (by decide +kernel)) (Block.ok.part holds39_117 0 616 (by decide +kernel)))

theorem holds38_130 : Block.ok 8 data38_130 :=
  Block.pass (b := (Block.add (Block.part data39_115 1041 3054) (Block.part data39_116 0 875))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_115 1041 3054 (by decide +kernel)) (Block.ok.part holds39_116 0 875 (by decide +kernel)))

theorem holds38_129 : Block.ok 8 data38_129 :=
  Block.pass (b := (Block.add (Block.part data39_114 1226 2869) (Block.part data39_115 0 1041))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_114 1226 2869 (by decide +kernel)) (Block.ok.part holds39_115 0 1041 (by decide +kernel)))

theorem holds38_128 : Block.ok 8 data38_128 :=
  Block.pass (b := (Block.add (Block.part data39_113 1379 2715) (Block.part data39_114 0 1226))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_113 1379 2715 (by decide +kernel)) (Block.ok.part holds39_114 0 1226 (by decide +kernel)))

theorem holds38_127 : Block.ok 8 data38_127 :=
  Block.pass (b := (Block.add (Block.part data39_112 1478 2617) (Block.part data39_113 0 1379))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_112 1478 2617 (by decide +kernel)) (Block.ok.part holds39_113 0 1379 (by decide +kernel)))

theorem holds38_126 : Block.ok 8 data38_126 :=
  Block.pass (b := (Block.add (Block.part data39_111 1508 2587) (Block.part data39_112 0 1478))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_111 1508 2587 (by decide +kernel)) (Block.ok.part holds39_112 0 1478 (by decide +kernel)))

theorem holds38_125 : Block.ok 8 data38_125 :=
  Block.pass (b := (Block.add (Block.part data39_110 1497 2598) (Block.part data39_111 0 1508))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_110 1497 2598 (by decide +kernel)) (Block.ok.part holds39_111 0 1508 (by decide +kernel)))

theorem holds38_124 : Block.ok 8 data38_124 :=
  Block.pass (b := (Block.add (Block.part data39_109 1546 2548) (Block.part data39_110 0 1497))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_109 1546 2548 (by decide +kernel)) (Block.ok.part holds39_110 0 1497 (by decide +kernel)))

theorem holds38_123 : Block.ok 8 data38_123 :=
  Block.pass (b := (Block.add (Block.part data39_108 1694 2401) (Block.part data39_109 0 1546))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_108 1694 2401 (by decide +kernel)) (Block.ok.part holds39_109 0 1546 (by decide +kernel)))
