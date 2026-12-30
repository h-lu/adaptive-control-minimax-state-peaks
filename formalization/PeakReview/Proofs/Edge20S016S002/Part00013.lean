module

public import PeakReview.Proofs.Edge20S016S002.Part00006

/-! Terminal root 20. The kernel checks every transition on 162,785 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_11 : Block.ok 20 data3_11 :=
  Block.pass (b := (Block.part data4_10 661 3118)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_10 661 3118 (by decide +kernel))

theorem holds3_10 : Block.ok 20 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_9 1169 2609) (Block.part data4_10 0 661))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 1169 2609 (by decide +kernel)) (Block.ok.part holds4_10 0 661 (by decide +kernel)))

theorem holds3_9 : Block.ok 20 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_8 1828 1950) (Block.part data4_9 0 1169))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 1828 1950 (by decide +kernel)) (Block.ok.part holds4_9 0 1169 (by decide +kernel)))

theorem holds3_8 : Block.ok 20 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_7 2457 1321) (Block.part data4_8 0 1828))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2457 1321 (by decide +kernel)) (Block.ok.part holds4_8 0 1828 (by decide +kernel)))

theorem holds3_7 : Block.ok 20 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 2878 900) (Block.part data4_7 0 2457))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 2878 900 (by decide +kernel)) (Block.ok.part holds4_7 0 2457 (by decide +kernel)))

theorem holds3_6 : Block.ok 20 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 3188 591) (Block.part data4_6 0 2878))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3188 591 (by decide +kernel)) (Block.ok.part holds4_6 0 2878 (by decide +kernel)))

theorem holds3_5 : Block.ok 20 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 3413 365) (Block.part data4_5 0 3188))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3413 365 (by decide +kernel)) (Block.ok.part holds4_5 0 3188 (by decide +kernel)))

theorem holds3_4 : Block.ok 20 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 3646 132) (Block.part data4_4 0 3413))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3646 132 (by decide +kernel)) (Block.ok.part holds4_4 0 3413 (by decide +kernel)))

theorem holds3_3 : Block.ok 20 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 3648 130) (Block.part data4_3 0 3646))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3648 130 (by decide +kernel)) (Block.ok.part holds4_3 0 3646 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 3655 123) (Block.part data4_2 0 3648))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3655 123 (by decide +kernel)) (Block.ok.part holds4_2 0 3648 (by decide +kernel)))

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3733 45) (Block.part data4_1 0 3655))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3733 45 (by decide +kernel)) (Block.ok.part holds4_1 0 3655 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3733)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3733 (by decide +kernel))

theorem holds2_10 : Block.ok 20 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_10 3478 248) data3_11)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 3478 248 (by decide +kernel)) holds3_11)

theorem holds2_9 : Block.ok 20 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_9 3165 561) (Block.part data3_10 0 3478))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3165 561 (by decide +kernel)) (Block.ok.part holds3_10 0 3478 (by decide +kernel)))

theorem holds2_8 : Block.ok 20 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 3069 656) (Block.part data3_9 0 3165))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3069 656 (by decide +kernel)) (Block.ok.part holds3_9 0 3165 (by decide +kernel)))

theorem holds2_7 : Block.ok 20 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 2907 819) (Block.part data3_8 0 3069))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2907 819 (by decide +kernel)) (Block.ok.part holds3_8 0 3069 (by decide +kernel)))

theorem holds2_6 : Block.ok 20 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 2672 1054) (Block.part data3_7 0 2907))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2672 1054 (by decide +kernel)) (Block.ok.part holds3_7 0 2907 (by decide +kernel)))

theorem holds2_5 : Block.ok 20 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 2296 1430) (Block.part data3_6 0 2672))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2296 1430 (by decide +kernel)) (Block.ok.part holds3_6 0 2672 (by decide +kernel)))

theorem holds2_4 : Block.ok 20 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 1890 1835) (Block.part data3_5 0 2296))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1890 1835 (by decide +kernel)) (Block.ok.part holds3_5 0 2296 (by decide +kernel)))

theorem holds2_3 : Block.ok 20 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 1560 2166) (Block.part data3_4 0 1890))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1560 2166 (by decide +kernel)) (Block.ok.part holds3_4 0 1890 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 1197 2529) (Block.part data3_3 0 1560))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1197 2529 (by decide +kernel)) (Block.ok.part holds3_3 0 1560 (by decide +kernel)))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 757 2969) (Block.part data3_2 0 1197))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 757 2969 (by decide +kernel)) (Block.ok.part holds3_2 0 1197 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 757))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 757 (by decide +kernel)))

theorem holds1_10 : Block.ok 20 data1_10 :=
  Block.pass (b := (Block.part data2_10 176 3816)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_10 176 3816 (by decide +kernel))

theorem holds1_9 : Block.ok 20 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 166 3826) (Block.part data2_10 0 176))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 166 3826 (by decide +kernel)) (Block.ok.part holds2_10 0 176 (by decide +kernel)))

theorem holds1_8 : Block.ok 20 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 230 3762) (Block.part data2_9 0 166))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 230 3762 (by decide +kernel)) (Block.ok.part holds2_9 0 166 (by decide +kernel)))

theorem holds1_7 : Block.ok 20 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 285 3707) (Block.part data2_8 0 230))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 285 3707 (by decide +kernel)) (Block.ok.part holds2_8 0 230 (by decide +kernel)))

theorem holds1_6 : Block.ok 20 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 328 3664) (Block.part data2_7 0 285))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 328 3664 (by decide +kernel)) (Block.ok.part holds2_7 0 285 (by decide +kernel)))

theorem holds1_5 : Block.ok 20 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 338 3653) (Block.part data2_6 0 328))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 338 3653 (by decide +kernel)) (Block.ok.part holds2_6 0 328 (by decide +kernel)))

theorem holds1_4 : Block.ok 20 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 329 3663) (Block.part data2_5 0 338))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 329 3663 (by decide +kernel)) (Block.ok.part holds2_5 0 338 (by decide +kernel)))

theorem holds1_3 : Block.ok 20 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 465 3527) (Block.part data2_4 0 329))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 465 3527 (by decide +kernel)) (Block.ok.part holds2_4 0 329 (by decide +kernel)))

theorem holds1_2 : Block.ok 20 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 422 3570) (Block.part data2_3 0 465))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 422 3570 (by decide +kernel)) (Block.ok.part holds2_3 0 465 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 243 3749) (Block.part data2_2 0 422))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 243 3749 (by decide +kernel)) (Block.ok.part holds2_2 0 422 (by decide +kernel)))

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 243))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 243 (by decide +kernel)))

theorem holds0_10 : Block.ok 20 data0_10 :=
  Block.pass (b := (Block.part data1_10 317 3576)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_10 317 3576 (by decide +kernel))

theorem holds0_9 : Block.ok 20 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 453 3439) (Block.part data1_10 0 317))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 453 3439 (by decide +kernel)) (Block.ok.part holds1_10 0 317 (by decide +kernel)))

theorem holds0_8 : Block.ok 20 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 743 3149) (Block.part data1_9 0 453))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 743 3149 (by decide +kernel)) (Block.ok.part holds1_9 0 453 (by decide +kernel)))

theorem holds0_7 : Block.ok 20 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 847 3045) (Block.part data1_8 0 743))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 847 3045 (by decide +kernel)) (Block.ok.part holds1_8 0 743 (by decide +kernel)))

theorem holds0_6 : Block.ok 20 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 769 3123) (Block.part data1_7 0 847))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 769 3123 (by decide +kernel)) (Block.ok.part holds1_7 0 847 (by decide +kernel)))

theorem holds0_5 : Block.ok 20 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 672 3221) (Block.part data1_6 0 769))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 672 3221 (by decide +kernel)) (Block.ok.part holds1_6 0 769 (by decide +kernel)))

theorem holds0_4 : Block.ok 20 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 533 3359) (Block.part data1_5 0 672))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 533 3359 (by decide +kernel)) (Block.ok.part holds1_5 0 672 (by decide +kernel)))

theorem holds0_3 : Block.ok 20 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 458 3434) (Block.part data1_4 0 533))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 458 3434 (by decide +kernel)) (Block.ok.part holds1_4 0 533 (by decide +kernel)))
