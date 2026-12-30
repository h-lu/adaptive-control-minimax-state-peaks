module

public import PeakReview.Proofs.Press12.Part00072

/-! Terminal root 12. The kernel checks every transition on 147,420 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds38_10 : Block.ok 12 data38_10 :=
  Block.pass (b := (Block.add (Block.part data39_8 2638 1447) (Block.part data39_9 0 1937))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_8 2638 1447 (by decide +kernel)) (Block.ok.part holds39_9 0 1937 (by decide +kernel)))

theorem holds38_9 : Block.ok 12 data38_9 :=
  Block.pass (b := (Block.add (Block.part data39_7 3304 782) (Block.part data39_8 0 2638))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_7 3304 782 (by decide +kernel)) (Block.ok.part holds39_8 0 2638 (by decide +kernel)))

theorem holds38_8 : Block.ok 12 data38_8 :=
  Block.pass (b := (Block.add (Block.part data39_6 3886 200) (Block.part data39_7 0 3304))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_6 3886 200 (by decide +kernel)) (Block.ok.part holds39_7 0 3304 (by decide +kernel)))

theorem holds38_7 : Block.ok 12 data38_7 :=
  Block.pass (b := (Block.part data39_6 601 3285)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_6 601 3285 (by decide +kernel))

theorem holds38_6 : Block.ok 12 data38_6 :=
  Block.pass (b := (Block.add (Block.part data39_5 1304 2781) (Block.part data39_6 0 601))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_5 1304 2781 (by decide +kernel)) (Block.ok.part holds39_6 0 601 (by decide +kernel)))

theorem holds38_5 : Block.ok 12 data38_5 :=
  Block.pass (b := (Block.add (Block.part data39_4 2006 2080) (Block.part data39_5 0 1304))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_4 2006 2080 (by decide +kernel)) (Block.ok.part holds39_5 0 1304 (by decide +kernel)))

theorem holds38_4 : Block.ok 12 data38_4 :=
  Block.pass (b := (Block.add (Block.part data39_3 2605 1481) (Block.part data39_4 0 2006))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_3 2605 1481 (by decide +kernel)) (Block.ok.part holds39_4 0 2006 (by decide +kernel)))

theorem holds38_3 : Block.ok 12 data38_3 :=
  Block.pass (b := (Block.add (Block.part data39_2 3073 1012) (Block.part data39_3 0 2605))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_2 3073 1012 (by decide +kernel)) (Block.ok.part holds39_3 0 2605 (by decide +kernel)))

theorem holds38_2 : Block.ok 12 data38_2 :=
  Block.pass (b := (Block.add (Block.part data39_1 3522 564) (Block.part data39_2 0 3073))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_1 3522 564 (by decide +kernel)) (Block.ok.part holds39_2 0 3073 (by decide +kernel)))

theorem holds38_1 : Block.ok 12 data38_1 :=
  Block.pass (b := (Block.add (Block.part data39_0 3796 289) (Block.part data39_1 0 3522))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_0 3796 289 (by decide +kernel)) (Block.ok.part holds39_1 0 3522 (by decide +kernel)))

theorem holds38_0 : Block.ok 12 data38_0 :=
  Block.pass (b := (Block.part data39_0 0 3796)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_0 0 3796 (by decide +kernel))

theorem holds37_145 : Block.ok 12 data37_145 :=
  Block.pass (b := (Block.part data38_134 1495 2598)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_134 1495 2598 (by decide +kernel))

theorem holds37_144 : Block.ok 12 data37_144 :=
  Block.pass (b := (Block.add (Block.part data38_133 2745 1348) (Block.part data38_134 0 1495))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_133 2745 1348 (by decide +kernel)) (Block.ok.part holds38_134 0 1495 (by decide +kernel)))

theorem holds37_143 : Block.ok 12 data37_143 :=
  Block.pass (b := (Block.add (Block.part data38_132 3634 459) (Block.part data38_133 0 2745))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_132 3634 459 (by decide +kernel)) (Block.ok.part holds38_133 0 2745 (by decide +kernel)))

theorem holds37_142 : Block.ok 12 data37_142 :=
  Block.pass (b := (Block.part data38_132 419 3215)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_132 419 3215 (by decide +kernel))

theorem holds37_141 : Block.ok 12 data37_141 :=
  Block.pass (b := (Block.add (Block.part data38_131 1275 2818) (Block.part data38_132 0 419))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_131 1275 2818 (by decide +kernel)) (Block.ok.part holds38_132 0 419 (by decide +kernel)))

theorem holds37_140 : Block.ok 12 data37_140 :=
  Block.pass (b := (Block.add (Block.part data38_130 2090 2003) (Block.part data38_131 0 1275))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_130 2090 2003 (by decide +kernel)) (Block.ok.part holds38_131 0 1275 (by decide +kernel)))

theorem holds37_139 : Block.ok 12 data37_139 :=
  Block.pass (b := (Block.add (Block.part data38_129 2835 1258) (Block.part data38_130 0 2090))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_129 2835 1258 (by decide +kernel)) (Block.ok.part holds38_130 0 2090 (by decide +kernel)))

theorem holds37_138 : Block.ok 12 data37_138 :=
  Block.pass (b := (Block.add (Block.part data38_128 3608 485) (Block.part data38_129 0 2835))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_128 3608 485 (by decide +kernel)) (Block.ok.part holds38_129 0 2835 (by decide +kernel)))

theorem holds37_137 : Block.ok 12 data37_137 :=
  Block.pass (b := (Block.part data38_128 238 3370)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_128 238 3370 (by decide +kernel))

theorem holds37_136 : Block.ok 12 data37_136 :=
  Block.pass (b := (Block.add (Block.part data38_127 1010 3083) (Block.part data38_128 0 238))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_127 1010 3083 (by decide +kernel)) (Block.ok.part holds38_128 0 238 (by decide +kernel)))

theorem holds37_135 : Block.ok 12 data37_135 :=
  Block.pass (b := (Block.add (Block.part data38_126 1779 2313) (Block.part data38_127 0 1010))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_126 1779 2313 (by decide +kernel)) (Block.ok.part holds38_127 0 1010 (by decide +kernel)))

theorem holds37_134 : Block.ok 12 data37_134 :=
  Block.pass (b := (Block.add (Block.part data38_125 2388 1705) (Block.part data38_126 0 1779))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_125 2388 1705 (by decide +kernel)) (Block.ok.part holds38_126 0 1779 (by decide +kernel)))

theorem holds37_133 : Block.ok 12 data37_133 :=
  Block.pass (b := (Block.add (Block.part data38_124 2986 1107) (Block.part data38_125 0 2388))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_124 2986 1107 (by decide +kernel)) (Block.ok.part holds38_125 0 2388 (by decide +kernel)))

theorem holds37_132 : Block.ok 12 data37_132 :=
  Block.pass (b := (Block.add (Block.part data38_123 3582 511) (Block.part data38_124 0 2986))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_123 3582 511 (by decide +kernel)) (Block.ok.part holds38_124 0 2986 (by decide +kernel)))

theorem holds37_131 : Block.ok 12 data37_131 :=
  Block.pass (b := (Block.add (Block.part data38_122 3999 94) (Block.part data38_123 0 3582))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_122 3999 94 (by decide +kernel)) (Block.ok.part holds38_123 0 3582 (by decide +kernel)))

theorem holds37_130 : Block.ok 12 data37_130 :=
  Block.pass (b := (Block.part data38_122 249 3750)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_122 249 3750 (by decide +kernel))

theorem holds37_129 : Block.ok 12 data37_129 :=
  Block.pass (b := (Block.add (Block.part data38_121 643 3450) (Block.part data38_122 0 249))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_121 643 3450 (by decide +kernel)) (Block.ok.part holds38_122 0 249 (by decide +kernel)))

theorem holds37_128 : Block.ok 12 data37_128 :=
  Block.pass (b := (Block.add (Block.part data38_120 870 3223) (Block.part data38_121 0 643))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_120 870 3223 (by decide +kernel)) (Block.ok.part holds38_121 0 643 (by decide +kernel)))

theorem holds37_127 : Block.ok 12 data37_127 :=
  Block.pass (b := (Block.add (Block.part data38_119 1039 3054) (Block.part data38_120 0 870))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_119 1039 3054 (by decide +kernel)) (Block.ok.part holds38_120 0 870 (by decide +kernel)))

theorem holds37_126 : Block.ok 12 data37_126 :=
  Block.pass (b := (Block.add (Block.part data38_118 1318 2774) (Block.part data38_119 0 1039))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_118 1318 2774 (by decide +kernel)) (Block.ok.part holds38_119 0 1039 (by decide +kernel)))

theorem holds37_125 : Block.ok 12 data37_125 :=
  Block.pass (b := (Block.add (Block.part data38_117 1642 2451) (Block.part data38_118 0 1318))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_117 1642 2451 (by decide +kernel)) (Block.ok.part holds38_118 0 1318 (by decide +kernel)))

theorem holds37_124 : Block.ok 12 data37_124 :=
  Block.pass (b := (Block.add (Block.part data38_116 2009 2084) (Block.part data38_117 0 1642))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_116 2009 2084 (by decide +kernel)) (Block.ok.part holds38_117 0 1642 (by decide +kernel)))

theorem holds37_123 : Block.ok 12 data37_123 :=
  Block.pass (b := (Block.add (Block.part data38_115 2265 1828) (Block.part data38_116 0 2009))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_115 2265 1828 (by decide +kernel)) (Block.ok.part holds38_116 0 2009 (by decide +kernel)))

theorem holds37_122 : Block.ok 12 data37_122 :=
  Block.pass (b := (Block.add (Block.part data38_114 2333 1760) (Block.part data38_115 0 2265))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_114 2333 1760 (by decide +kernel)) (Block.ok.part holds38_115 0 2265 (by decide +kernel)))

theorem holds37_121 : Block.ok 12 data37_121 :=
  Block.pass (b := (Block.add (Block.part data38_113 2568 1525) (Block.part data38_114 0 2333))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_113 2568 1525 (by decide +kernel)) (Block.ok.part holds38_114 0 2333 (by decide +kernel)))
