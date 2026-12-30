module

public import PeakReview.Proofs.Press8.Part00121

/-! Terminal root 8. The kernel checks every transition on 147,061 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds38_14 : Block.ok 8 data38_14 :=
  Block.pass (b := (Block.add (Block.part data39_11 931 3163) (Block.part data39_12 0 299))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_11 931 3163 (by decide +kernel)) (Block.ok.part holds39_12 0 299 (by decide +kernel)))

theorem holds38_13 : Block.ok 8 data38_13 :=
  Block.pass (b := (Block.add (Block.part data39_10 1596 2499) (Block.part data39_11 0 931))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_10 1596 2499 (by decide +kernel)) (Block.ok.part holds39_11 0 931 (by decide +kernel)))

theorem holds38_12 : Block.ok 8 data38_12 :=
  Block.pass (b := (Block.add (Block.part data39_9 2172 1923) (Block.part data39_10 0 1596))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_9 2172 1923 (by decide +kernel)) (Block.ok.part holds39_10 0 1596 (by decide +kernel)))

theorem holds38_11 : Block.ok 8 data38_11 :=
  Block.pass (b := (Block.add (Block.part data39_8 2786 1309) (Block.part data39_9 0 2172))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_8 2786 1309 (by decide +kernel)) (Block.ok.part holds39_9 0 2172 (by decide +kernel)))

theorem holds38_10 : Block.ok 8 data38_10 :=
  Block.pass (b := (Block.add (Block.part data39_7 3396 698) (Block.part data39_8 0 2786))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_7 3396 698 (by decide +kernel)) (Block.ok.part holds39_8 0 2786 (by decide +kernel)))

theorem holds38_9 : Block.ok 8 data38_9 :=
  Block.pass (b := (Block.add (Block.part data39_6 3923 172) (Block.part data39_7 0 3396))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_6 3923 172 (by decide +kernel)) (Block.ok.part holds39_7 0 3396 (by decide +kernel)))

theorem holds38_8 : Block.ok 8 data38_8 :=
  Block.pass (b := (Block.part data39_6 399 3524)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_6 399 3524 (by decide +kernel))

theorem holds38_7 : Block.ok 8 data38_7 :=
  Block.pass (b := (Block.add (Block.part data39_5 1064 3031) (Block.part data39_6 0 399))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_5 1064 3031 (by decide +kernel)) (Block.ok.part holds39_6 0 399 (by decide +kernel)))

theorem holds38_6 : Block.ok 8 data38_6 :=
  Block.pass (b := (Block.add (Block.part data39_4 1835 2260) (Block.part data39_5 0 1064))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_4 1835 2260 (by decide +kernel)) (Block.ok.part holds39_5 0 1064 (by decide +kernel)))

theorem holds38_5 : Block.ok 8 data38_5 :=
  Block.pass (b := (Block.add (Block.part data39_3 2718 1376) (Block.part data39_4 0 1835))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_3 2718 1376 (by decide +kernel)) (Block.ok.part holds39_4 0 1835 (by decide +kernel)))

theorem holds38_4 : Block.ok 8 data38_4 :=
  Block.pass (b := (Block.add (Block.part data39_2 3633 462) (Block.part data39_3 0 2718))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_2 3633 462 (by decide +kernel)) (Block.ok.part holds39_3 0 2718 (by decide +kernel)))

theorem holds38_3 : Block.ok 8 data38_3 :=
  Block.pass (b := (Block.part data39_2 616 3017)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_2 616 3017 (by decide +kernel))

theorem holds38_2 : Block.ok 8 data38_2 :=
  Block.pass (b := (Block.add (Block.part data39_1 1727 2368) (Block.part data39_2 0 616))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_1 1727 2368 (by decide +kernel)) (Block.ok.part holds39_2 0 616 (by decide +kernel)))

theorem holds38_1 : Block.ok 8 data38_1 :=
  Block.pass (b := (Block.add (Block.part data39_0 2885 1209) (Block.part data39_1 0 1727))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_0 2885 1209 (by decide +kernel)) (Block.ok.part holds39_1 0 1727 (by decide +kernel)))

theorem holds38_0 : Block.ok 8 data38_0 :=
  Block.pass (b := (Block.part data39_0 0 2885)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_0 0 2885 (by decide +kernel))

theorem holds37_155 : Block.ok 8 data37_155 :=
  Block.pass (b := (Block.part data38_157 196 3877)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_157 196 3877 (by decide +kernel))

theorem holds37_154 : Block.ok 8 data37_154 :=
  Block.pass (b := (Block.add (Block.part data38_156 174 3899) (Block.part data38_157 0 196))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_156 174 3899 (by decide +kernel)) (Block.ok.part holds38_157 0 196 (by decide +kernel)))

theorem holds37_153 : Block.ok 8 data37_153 :=
  Block.pass (b := (Block.add (Block.part data38_154 4036 37) (Block.add data38_155 (Block.part data38_156 0 174)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_154 4036 37 (by decide +kernel)) (Block.ok.add holds38_155 (Block.ok.part holds38_156 0 174 (by decide +kernel))))

theorem holds37_152 : Block.ok 8 data37_152 :=
  Block.pass (b := (Block.part data38_154 124 3912)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_154 124 3912 (by decide +kernel))

theorem holds37_151 : Block.ok 8 data37_151 :=
  Block.pass (b := (Block.add (Block.part data38_153 68 4005) (Block.part data38_154 0 124))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_153 68 4005 (by decide +kernel)) (Block.ok.part holds38_154 0 124 (by decide +kernel)))

theorem holds37_150 : Block.ok 8 data37_150 :=
  Block.pass (b := (Block.add (Block.part data38_151 3878 195) (Block.add data38_152 (Block.part data38_153 0 68)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_151 3878 195 (by decide +kernel)) (Block.ok.add holds38_152 (Block.ok.part holds38_153 0 68 (by decide +kernel))))

theorem holds37_149 : Block.ok 8 data37_149 :=
  Block.pass (b := (Block.add (Block.part data38_150 3668 404) (Block.part data38_151 0 3878))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_150 3668 404 (by decide +kernel)) (Block.ok.part holds38_151 0 3878 (by decide +kernel)))

theorem holds37_148 : Block.ok 8 data37_148 :=
  Block.pass (b := (Block.add (Block.part data38_149 3630 443) (Block.part data38_150 0 3668))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_149 3630 443 (by decide +kernel)) (Block.ok.part holds38_150 0 3668 (by decide +kernel)))

theorem holds37_147 : Block.ok 8 data37_147 :=
  Block.pass (b := (Block.add (Block.part data38_148 3537 536) (Block.part data38_149 0 3630))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_148 3537 536 (by decide +kernel)) (Block.ok.part holds38_149 0 3630 (by decide +kernel)))

theorem holds37_146 : Block.ok 8 data37_146 :=
  Block.pass (b := (Block.add (Block.part data38_147 3387 685) (Block.part data38_148 0 3537))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_147 3387 685 (by decide +kernel)) (Block.ok.part holds38_148 0 3537 (by decide +kernel)))

theorem holds37_145 : Block.ok 8 data37_145 :=
  Block.pass (b := (Block.add (Block.part data38_146 3411 662) (Block.part data38_147 0 3387))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_146 3411 662 (by decide +kernel)) (Block.ok.part holds38_147 0 3387 (by decide +kernel)))

theorem holds37_144 : Block.ok 8 data37_144 :=
  Block.pass (b := (Block.add (Block.part data38_145 3397 675) (Block.part data38_146 0 3411))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_145 3397 675 (by decide +kernel)) (Block.ok.part holds38_146 0 3411 (by decide +kernel)))

theorem holds37_143 : Block.ok 8 data37_143 :=
  Block.pass (b := (Block.add (Block.part data38_144 3479 594) (Block.part data38_145 0 3397))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_144 3479 594 (by decide +kernel)) (Block.ok.part holds38_145 0 3397 (by decide +kernel)))

theorem holds37_142 : Block.ok 8 data37_142 :=
  Block.pass (b := (Block.add (Block.part data38_143 3515 558) (Block.part data38_144 0 3479))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_143 3515 558 (by decide +kernel)) (Block.ok.part holds38_144 0 3479 (by decide +kernel)))

theorem holds37_141 : Block.ok 8 data37_141 :=
  Block.pass (b := (Block.add (Block.part data38_142 3610 462) (Block.part data38_143 0 3515))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_142 3610 462 (by decide +kernel)) (Block.ok.part holds38_143 0 3515 (by decide +kernel)))

theorem holds37_140 : Block.ok 8 data37_140 :=
  Block.pass (b := (Block.add (Block.part data38_141 3615 458) (Block.part data38_142 0 3610))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_141 3615 458 (by decide +kernel)) (Block.ok.part holds38_142 0 3610 (by decide +kernel)))

theorem holds37_139 : Block.ok 8 data37_139 :=
  Block.pass (b := (Block.add (Block.part data38_140 3520 552) (Block.part data38_141 0 3615))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_140 3520 552 (by decide +kernel)) (Block.ok.part holds38_141 0 3615 (by decide +kernel)))

theorem holds37_138 : Block.ok 8 data37_138 :=
  Block.pass (b := (Block.add (Block.part data38_139 3400 673) (Block.part data38_140 0 3520))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_139 3400 673 (by decide +kernel)) (Block.ok.part holds38_140 0 3520 (by decide +kernel)))

theorem holds37_137 : Block.ok 8 data37_137 :=
  Block.pass (b := (Block.add (Block.part data38_138 3487 586) (Block.part data38_139 0 3400))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_138 3487 586 (by decide +kernel)) (Block.ok.part holds38_139 0 3400 (by decide +kernel)))

theorem holds37_136 : Block.ok 8 data37_136 :=
  Block.pass (b := (Block.add (Block.part data38_137 3451 621) (Block.part data38_138 0 3487))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_137 3451 621 (by decide +kernel)) (Block.ok.part holds38_138 0 3487 (by decide +kernel)))

theorem holds37_135 : Block.ok 8 data37_135 :=
  Block.pass (b := (Block.add (Block.part data38_136 3412 661) (Block.part data38_137 0 3451))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_136 3412 661 (by decide +kernel)) (Block.ok.part holds38_137 0 3451 (by decide +kernel)))
