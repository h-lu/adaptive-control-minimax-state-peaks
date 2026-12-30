module

public import PeakReview.Proofs.Press8.Part00145

/-! Terminal root 8. The kernel checks every transition on 147,149 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds37_26 : Block.ok 8 data37_26 :=
  Block.pass (b := (Block.add (Block.part data38_26 3530 543) (Block.part data38_27 0 3643))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_26 3530 543 (by decide +kernel)) (Block.ok.part holds38_27 0 3643 (by decide +kernel)))

theorem holds37_25 : Block.ok 8 data37_25 :=
  Block.pass (b := (Block.add (Block.part data38_25 3447 625) (Block.part data38_26 0 3530))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_25 3447 625 (by decide +kernel)) (Block.ok.part holds38_26 0 3530 (by decide +kernel)))

theorem holds37_24 : Block.ok 8 data37_24 :=
  Block.pass (b := (Block.add (Block.part data38_24 3491 582) (Block.part data38_25 0 3447))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_24 3491 582 (by decide +kernel)) (Block.ok.part holds38_25 0 3447 (by decide +kernel)))

theorem holds37_23 : Block.ok 8 data37_23 :=
  Block.pass (b := (Block.add (Block.part data38_23 3436 637) (Block.part data38_24 0 3491))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_23 3436 637 (by decide +kernel)) (Block.ok.part holds38_24 0 3491 (by decide +kernel)))

theorem holds37_22 : Block.ok 8 data37_22 :=
  Block.pass (b := (Block.add (Block.part data38_22 3319 753) (Block.part data38_23 0 3436))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_22 3319 753 (by decide +kernel)) (Block.ok.part holds38_23 0 3436 (by decide +kernel)))

theorem holds37_21 : Block.ok 8 data37_21 :=
  Block.pass (b := (Block.add (Block.part data38_21 3059 1014) (Block.part data38_22 0 3319))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_21 3059 1014 (by decide +kernel)) (Block.ok.part holds38_22 0 3319 (by decide +kernel)))

theorem holds37_20 : Block.ok 8 data37_20 :=
  Block.pass (b := (Block.add (Block.part data38_20 2816 1256) (Block.part data38_21 0 3059))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_20 2816 1256 (by decide +kernel)) (Block.ok.part holds38_21 0 3059 (by decide +kernel)))

theorem holds37_19 : Block.ok 8 data37_19 :=
  Block.pass (b := (Block.add (Block.part data38_19 2501 1572) (Block.part data38_20 0 2816))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_19 2501 1572 (by decide +kernel)) (Block.ok.part holds38_20 0 2816 (by decide +kernel)))

theorem holds37_18 : Block.ok 8 data37_18 :=
  Block.pass (b := (Block.add (Block.part data38_18 2228 1845) (Block.part data38_19 0 2501))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_18 2228 1845 (by decide +kernel)) (Block.ok.part holds38_19 0 2501 (by decide +kernel)))

theorem holds37_17 : Block.ok 8 data37_17 :=
  Block.pass (b := (Block.add (Block.part data38_17 1951 2121) (Block.part data38_18 0 2228))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_17 1951 2121 (by decide +kernel)) (Block.ok.part holds38_18 0 2228 (by decide +kernel)))

theorem holds37_16 : Block.ok 8 data37_16 :=
  Block.pass (b := (Block.add (Block.part data38_16 1590 2483) (Block.part data38_17 0 1951))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_16 1590 2483 (by decide +kernel)) (Block.ok.part holds38_17 0 1951 (by decide +kernel)))

theorem holds37_15 : Block.ok 8 data37_15 :=
  Block.pass (b := (Block.add (Block.part data38_15 1352 2720) (Block.part data38_16 0 1590))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_15 1352 2720 (by decide +kernel)) (Block.ok.part holds38_16 0 1590 (by decide +kernel)))

theorem holds37_14 : Block.ok 8 data37_14 :=
  Block.pass (b := (Block.add (Block.part data38_14 1086 2987) (Block.part data38_15 0 1352))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_14 1086 2987 (by decide +kernel)) (Block.ok.part holds38_15 0 1352 (by decide +kernel)))

theorem holds37_13 : Block.ok 8 data37_13 :=
  Block.pass (b := (Block.add (Block.part data38_13 1097 2976) (Block.part data38_14 0 1086))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_13 1097 2976 (by decide +kernel)) (Block.ok.part holds38_14 0 1086 (by decide +kernel)))

theorem holds37_12 : Block.ok 8 data37_12 :=
  Block.pass (b := (Block.add (Block.part data38_12 1075 2997) (Block.part data38_13 0 1097))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_12 1075 2997 (by decide +kernel)) (Block.ok.part holds38_13 0 1097 (by decide +kernel)))

theorem holds37_11 : Block.ok 8 data37_11 :=
  Block.pass (b := (Block.add (Block.part data38_11 875 3198) (Block.part data38_12 0 1075))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_11 875 3198 (by decide +kernel)) (Block.ok.part holds38_12 0 1075 (by decide +kernel)))

theorem holds37_10 : Block.ok 8 data37_10 :=
  Block.pass (b := (Block.add (Block.part data38_10 829 3243) (Block.part data38_11 0 875))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_10 829 3243 (by decide +kernel)) (Block.ok.part holds38_11 0 875 (by decide +kernel)))

theorem holds37_9 : Block.ok 8 data37_9 :=
  Block.pass (b := (Block.add (Block.part data38_9 832 3241) (Block.part data38_10 0 829))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_9 832 3241 (by decide +kernel)) (Block.ok.part holds38_10 0 829 (by decide +kernel)))

theorem holds37_8 : Block.ok 8 data37_8 :=
  Block.pass (b := (Block.add (Block.part data38_8 764 3309) (Block.part data38_9 0 832))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_8 764 3309 (by decide +kernel)) (Block.ok.part holds38_9 0 832 (by decide +kernel)))

theorem holds37_7 : Block.ok 8 data37_7 :=
  Block.pass (b := (Block.add (Block.part data38_7 657 3415) (Block.part data38_8 0 764))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_7 657 3415 (by decide +kernel)) (Block.ok.part holds38_8 0 764 (by decide +kernel)))

theorem holds37_6 : Block.ok 8 data37_6 :=
  Block.pass (b := (Block.add (Block.part data38_6 575 3498) (Block.part data38_7 0 657))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_6 575 3498 (by decide +kernel)) (Block.ok.part holds38_7 0 657 (by decide +kernel)))

theorem holds37_5 : Block.ok 8 data37_5 :=
  Block.pass (b := (Block.add (Block.part data38_5 635 3437) (Block.part data38_6 0 575))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_5 635 3437 (by decide +kernel)) (Block.ok.part holds38_6 0 575 (by decide +kernel)))

theorem holds37_4 : Block.ok 8 data37_4 :=
  Block.pass (b := (Block.add (Block.part data38_4 614 3459) (Block.part data38_5 0 635))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_4 614 3459 (by decide +kernel)) (Block.ok.part holds38_5 0 635 (by decide +kernel)))

theorem holds37_3 : Block.ok 8 data37_3 :=
  Block.pass (b := (Block.add (Block.part data38_3 503 3570) (Block.part data38_4 0 614))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_3 503 3570 (by decide +kernel)) (Block.ok.part holds38_4 0 614 (by decide +kernel)))

theorem holds37_2 : Block.ok 8 data37_2 :=
  Block.pass (b := (Block.add (Block.part data38_2 350 3722) (Block.part data38_3 0 503))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_2 350 3722 (by decide +kernel)) (Block.ok.part holds38_3 0 503 (by decide +kernel)))

theorem holds37_1 : Block.ok 8 data37_1 :=
  Block.pass (b := (Block.add (Block.part data38_1 214 3859) (Block.part data38_2 0 350))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_1 214 3859 (by decide +kernel)) (Block.ok.part holds38_2 0 350 (by decide +kernel)))

theorem holds37_0 : Block.ok 8 data37_0 :=
  Block.pass (b := (Block.add data38_0 (Block.part data38_1 0 214))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds38_0 (Block.ok.part holds38_1 0 214 (by decide +kernel)))

theorem holds36_135 : Block.ok 8 data36_135 :=
  Block.pass (b := (Block.add (Block.part data37_154 3627 467) data37_155)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_154 3627 467 (by decide +kernel)) holds37_155)

theorem holds36_134 : Block.ok 8 data36_134 :=
  Block.pass (b := (Block.add (Block.part data37_153 3209 885) (Block.part data37_154 0 3627))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_153 3209 885 (by decide +kernel)) (Block.ok.part holds37_154 0 3627 (by decide +kernel)))

theorem holds36_133 : Block.ok 8 data36_133 :=
  Block.pass (b := (Block.add (Block.part data37_152 2620 1474) (Block.part data37_153 0 3209))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_152 2620 1474 (by decide +kernel)) (Block.ok.part holds37_153 0 3209 (by decide +kernel)))

theorem holds36_132 : Block.ok 8 data36_132 :=
  Block.pass (b := (Block.add (Block.part data37_151 2004 2090) (Block.part data37_152 0 2620))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_151 2004 2090 (by decide +kernel)) (Block.ok.part holds37_152 0 2620 (by decide +kernel)))

theorem holds36_131 : Block.ok 8 data36_131 :=
  Block.pass (b := (Block.add (Block.part data37_150 1297 2797) (Block.part data37_151 0 2004))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_150 1297 2797 (by decide +kernel)) (Block.ok.part holds37_151 0 2004 (by decide +kernel)))

theorem holds36_130 : Block.ok 8 data36_130 :=
  Block.pass (b := (Block.add (Block.part data37_149 567 3527) (Block.part data37_150 0 1297))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_149 567 3527 (by decide +kernel)) (Block.ok.part holds37_150 0 1297 (by decide +kernel)))

theorem holds36_129 : Block.ok 8 data36_129 :=
  Block.pass (b := (Block.add (Block.part data37_147 3728 366) (Block.add data37_148 (Block.part data37_149 0 567)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_147 3728 366 (by decide +kernel)) (Block.ok.add holds37_148 (Block.ok.part holds37_149 0 567 (by decide +kernel))))

theorem holds36_128 : Block.ok 8 data36_128 :=
  Block.pass (b := (Block.add (Block.part data37_146 2991 1103) (Block.part data37_147 0 3728))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_146 2991 1103 (by decide +kernel)) (Block.ok.part holds37_147 0 3728 (by decide +kernel)))

theorem holds36_127 : Block.ok 8 data36_127 :=
  Block.pass (b := (Block.add (Block.part data37_145 2205 1889) (Block.part data37_146 0 2991))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_145 2205 1889 (by decide +kernel)) (Block.ok.part holds37_146 0 2991 (by decide +kernel)))
