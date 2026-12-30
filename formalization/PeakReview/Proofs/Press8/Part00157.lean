module

public import PeakReview.Proofs.Press8.Part00151

/-! Terminal root 8. The kernel checks every transition on 146,456 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds36_126 : Block.ok 8 data36_126 :=
  Block.pass (b := (Block.add (Block.part data37_144 1495 2599) (Block.part data37_145 0 2205))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_144 1495 2599 (by decide +kernel)) (Block.ok.part holds37_145 0 2205 (by decide +kernel)))

theorem holds36_125 : Block.ok 8 data36_125 :=
  Block.pass (b := (Block.add (Block.part data37_143 767 3327) (Block.part data37_144 0 1495))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_143 767 3327 (by decide +kernel)) (Block.ok.part holds37_144 0 1495 (by decide +kernel)))

theorem holds36_124 : Block.ok 8 data36_124 :=
  Block.pass (b := (Block.add (Block.part data37_141 3982 111) (Block.add data37_142 (Block.part data37_143 0 767)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_141 3982 111 (by decide +kernel)) (Block.ok.add holds37_142 (Block.ok.part holds37_143 0 767 (by decide +kernel))))

theorem holds36_123 : Block.ok 8 data36_123 :=
  Block.pass (b := (Block.add (Block.part data37_140 3217 877) (Block.part data37_141 0 3982))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_140 3217 877 (by decide +kernel)) (Block.ok.part holds37_141 0 3982 (by decide +kernel)))

theorem holds36_122 : Block.ok 8 data36_122 :=
  Block.pass (b := (Block.add (Block.part data37_139 2437 1657) (Block.part data37_140 0 3217))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_139 2437 1657 (by decide +kernel)) (Block.ok.part holds37_140 0 3217 (by decide +kernel)))

theorem holds36_121 : Block.ok 8 data36_121 :=
  Block.pass (b := (Block.add (Block.part data37_138 1551 2543) (Block.part data37_139 0 2437))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_138 1551 2543 (by decide +kernel)) (Block.ok.part holds37_139 0 2437 (by decide +kernel)))

theorem holds36_120 : Block.ok 8 data36_120 :=
  Block.pass (b := (Block.add (Block.part data37_137 636 3458) (Block.part data37_138 0 1551))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_137 636 3458 (by decide +kernel)) (Block.ok.part holds37_138 0 1551 (by decide +kernel)))

theorem holds36_119 : Block.ok 8 data36_119 :=
  Block.pass (b := (Block.add (Block.part data37_135 3957 137) (Block.add data37_136 (Block.part data37_137 0 636)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_135 3957 137 (by decide +kernel)) (Block.ok.add holds37_136 (Block.ok.part holds37_137 0 636 (by decide +kernel))))

theorem holds36_118 : Block.ok 8 data36_118 :=
  Block.pass (b := (Block.add (Block.part data37_134 3137 956) (Block.part data37_135 0 3957))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_134 3137 956 (by decide +kernel)) (Block.ok.part holds37_135 0 3957 (by decide +kernel)))

theorem holds36_117 : Block.ok 8 data36_117 :=
  Block.pass (b := (Block.add (Block.part data37_133 2337 1757) (Block.part data37_134 0 3137))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_133 2337 1757 (by decide +kernel)) (Block.ok.part holds37_134 0 3137 (by decide +kernel)))

theorem holds36_116 : Block.ok 8 data36_116 :=
  Block.pass (b := (Block.add (Block.part data37_132 1504 2590) (Block.part data37_133 0 2337))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_132 1504 2590 (by decide +kernel)) (Block.ok.part holds37_133 0 2337 (by decide +kernel)))

theorem holds36_115 : Block.ok 8 data36_115 :=
  Block.pass (b := (Block.add (Block.part data37_131 628 3466) (Block.part data37_132 0 1504))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_131 628 3466 (by decide +kernel)) (Block.ok.part holds37_132 0 1504 (by decide +kernel)))

theorem holds36_114 : Block.ok 8 data36_114 :=
  Block.pass (b := (Block.add (Block.part data37_129 3826 268) (Block.add data37_130 (Block.part data37_131 0 628)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_129 3826 268 (by decide +kernel)) (Block.ok.add holds37_130 (Block.ok.part holds37_131 0 628 (by decide +kernel))))

theorem holds36_113 : Block.ok 8 data36_113 :=
  Block.pass (b := (Block.add (Block.part data37_128 2863 1231) (Block.part data37_129 0 3826))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_128 2863 1231 (by decide +kernel)) (Block.ok.part holds37_129 0 3826 (by decide +kernel)))

theorem holds36_112 : Block.ok 8 data36_112 :=
  Block.pass (b := (Block.add (Block.part data37_127 2025 2068) (Block.part data37_128 0 2863))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_127 2025 2068 (by decide +kernel)) (Block.ok.part holds37_128 0 2863 (by decide +kernel)))

theorem holds36_111 : Block.ok 8 data36_111 :=
  Block.pass (b := (Block.add (Block.part data37_126 1231 2863) (Block.part data37_127 0 2025))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_126 1231 2863 (by decide +kernel)) (Block.ok.part holds37_127 0 2025 (by decide +kernel)))

theorem holds36_110 : Block.ok 8 data36_110 :=
  Block.pass (b := (Block.add (Block.part data37_125 457 3637) (Block.part data37_126 0 1231))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_125 457 3637 (by decide +kernel)) (Block.ok.part holds37_126 0 1231 (by decide +kernel)))

theorem holds36_109 : Block.ok 8 data36_109 :=
  Block.pass (b := (Block.add (Block.part data37_123 3626 468) (Block.add data37_124 (Block.part data37_125 0 457)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_123 3626 468 (by decide +kernel)) (Block.ok.add holds37_124 (Block.ok.part holds37_125 0 457 (by decide +kernel))))

theorem holds36_108 : Block.ok 8 data36_108 :=
  Block.pass (b := (Block.add (Block.part data37_122 2693 1401) (Block.part data37_123 0 3626))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_122 2693 1401 (by decide +kernel)) (Block.ok.part holds37_123 0 3626 (by decide +kernel)))

theorem holds36_107 : Block.ok 8 data36_107 :=
  Block.pass (b := (Block.add (Block.part data37_121 1859 2235) (Block.part data37_122 0 2693))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_121 1859 2235 (by decide +kernel)) (Block.ok.part holds37_122 0 2693 (by decide +kernel)))

theorem holds36_106 : Block.ok 8 data36_106 :=
  Block.pass (b := (Block.add (Block.part data37_120 1066 3027) (Block.part data37_121 0 1859))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_120 1066 3027 (by decide +kernel)) (Block.ok.part holds37_121 0 1859 (by decide +kernel)))

theorem holds36_105 : Block.ok 8 data36_105 :=
  Block.pass (b := (Block.add (Block.part data37_119 428 3666) (Block.part data37_120 0 1066))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_119 428 3666 (by decide +kernel)) (Block.ok.part holds37_120 0 1066 (by decide +kernel)))

theorem holds36_104 : Block.ok 8 data36_104 :=
  Block.pass (b := (Block.add (Block.part data37_117 3692 402) (Block.add data37_118 (Block.part data37_119 0 428)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_117 3692 402 (by decide +kernel)) (Block.ok.add holds37_118 (Block.ok.part holds37_119 0 428 (by decide +kernel))))

theorem holds36_103 : Block.ok 8 data36_103 :=
  Block.pass (b := (Block.add (Block.part data37_116 2827 1267) (Block.part data37_117 0 3692))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_116 2827 1267 (by decide +kernel)) (Block.ok.part holds37_117 0 3692 (by decide +kernel)))

theorem holds36_102 : Block.ok 8 data36_102 :=
  Block.pass (b := (Block.add (Block.part data37_115 1974 2120) (Block.part data37_116 0 2827))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_115 1974 2120 (by decide +kernel)) (Block.ok.part holds37_116 0 2827 (by decide +kernel)))

theorem holds36_101 : Block.ok 8 data36_101 :=
  Block.pass (b := (Block.add (Block.part data37_114 1026 3068) (Block.part data37_115 0 1974))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_114 1026 3068 (by decide +kernel)) (Block.ok.part holds37_115 0 1974 (by decide +kernel)))

theorem holds36_100 : Block.ok 8 data36_100 :=
  Block.pass (b := (Block.add (Block.part data37_113 36 4057) (Block.part data37_114 0 1026))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_113 36 4057 (by decide +kernel)) (Block.ok.part holds37_114 0 1026 (by decide +kernel)))

theorem holds36_99 : Block.ok 8 data36_99 :=
  Block.pass (b := (Block.add (Block.part data37_111 3331 763) (Block.add data37_112 (Block.part data37_113 0 36)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_111 3331 763 (by decide +kernel)) (Block.ok.add holds37_112 (Block.ok.part holds37_113 0 36 (by decide +kernel))))

theorem holds36_98 : Block.ok 8 data36_98 :=
  Block.pass (b := (Block.add (Block.part data37_110 2527 1567) (Block.part data37_111 0 3331))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_110 2527 1567 (by decide +kernel)) (Block.ok.part holds37_111 0 3331 (by decide +kernel)))

theorem holds36_97 : Block.ok 8 data36_97 :=
  Block.pass (b := (Block.add (Block.part data37_109 1639 2455) (Block.part data37_110 0 2527))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_109 1639 2455 (by decide +kernel)) (Block.ok.part holds37_110 0 2527 (by decide +kernel)))

theorem holds36_96 : Block.ok 8 data36_96 :=
  Block.pass (b := (Block.add (Block.part data37_108 700 3394) (Block.part data37_109 0 1639))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_108 700 3394 (by decide +kernel)) (Block.ok.part holds37_109 0 1639 (by decide +kernel)))

theorem holds36_95 : Block.ok 8 data36_95 :=
  Block.pass (b := (Block.add (Block.part data37_106 3906 187) (Block.add data37_107 (Block.part data37_108 0 700)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_106 3906 187 (by decide +kernel)) (Block.ok.add holds37_107 (Block.ok.part holds37_108 0 700 (by decide +kernel))))

theorem holds36_94 : Block.ok 8 data36_94 :=
  Block.pass (b := (Block.add (Block.part data37_105 3047 1047) (Block.part data37_106 0 3906))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_105 3047 1047 (by decide +kernel)) (Block.ok.part holds37_106 0 3906 (by decide +kernel)))

theorem holds36_93 : Block.ok 8 data36_93 :=
  Block.pass (b := (Block.add (Block.part data37_104 2172 1922) (Block.part data37_105 0 3047))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_104 2172 1922 (by decide +kernel)) (Block.ok.part holds37_105 0 3047 (by decide +kernel)))

theorem holds36_92 : Block.ok 8 data36_92 :=
  Block.pass (b := (Block.add (Block.part data37_103 1400 2694) (Block.part data37_104 0 2172))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_103 1400 2694 (by decide +kernel)) (Block.ok.part holds37_104 0 2172 (by decide +kernel)))

theorem holds36_91 : Block.ok 8 data36_91 :=
  Block.pass (b := (Block.add (Block.part data37_102 581 3513) (Block.part data37_103 0 1400))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_102 581 3513 (by decide +kernel)) (Block.ok.part holds37_103 0 1400 (by decide +kernel)))
