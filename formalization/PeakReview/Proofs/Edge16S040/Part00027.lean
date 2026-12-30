module

public import PeakReview.Proofs.Edge16S040.Part00020

/-! Terminal root 16. The kernel checks every transition on 165,790 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S040
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_15 1162 2837) (Block.part data23_16 0 442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 1162 2837 (by decide +kernel)) (Block.ok.part holds23_16 0 442 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_14 1914 2085) (Block.part data23_15 0 1162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 1914 2085 (by decide +kernel)) (Block.ok.part holds23_15 0 1162 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_13 2480 1519) (Block.part data23_14 0 1914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 2480 1519 (by decide +kernel)) (Block.ok.part holds23_14 0 1914 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_12 3159 841) (Block.part data23_13 0 2480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 3159 841 (by decide +kernel)) (Block.ok.part holds23_13 0 2480 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_11 3820 179) (Block.part data23_12 0 3159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 3820 179 (by decide +kernel)) (Block.ok.part holds23_12 0 3159 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.part data23_11 348 3472)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_11 348 3472 (by decide +kernel))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_10 877 3122) (Block.part data23_11 0 348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 877 3122 (by decide +kernel)) (Block.ok.part holds23_11 0 348 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_9 1484 2515) (Block.part data23_10 0 877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 1484 2515 (by decide +kernel)) (Block.ok.part holds23_10 0 877 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_8 2115 1885) (Block.part data23_9 0 1484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 2115 1885 (by decide +kernel)) (Block.ok.part holds23_9 0 1484 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_7 2857 1142) (Block.part data23_8 0 2115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2857 1142 (by decide +kernel)) (Block.ok.part holds23_8 0 2115 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_6 3487 512) (Block.part data23_7 0 2857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 3487 512 (by decide +kernel)) (Block.ok.part holds23_7 0 2857 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.part data23_6 127 3360)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_6 127 3360 (by decide +kernel))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 1038 2961) (Block.part data23_6 0 127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 1038 2961 (by decide +kernel)) (Block.ok.part holds23_6 0 127 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 1875 2125) (Block.part data23_5 0 1038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1875 2125 (by decide +kernel)) (Block.ok.part holds23_5 0 1038 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 2389 1610) (Block.part data23_4 0 1875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2389 1610 (by decide +kernel)) (Block.ok.part holds23_4 0 1875 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 2943 1056) (Block.part data23_3 0 2389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2943 1056 (by decide +kernel)) (Block.ok.part holds23_3 0 2389 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 3273 726) (Block.part data23_2 0 2943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3273 726 (by decide +kernel)) (Block.ok.part holds23_2 0 2943 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3572 427) (Block.part data23_1 0 3273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3572 427 (by decide +kernel)) (Block.ok.part holds23_1 0 3273 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3572)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3572 (by decide +kernel))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.part data22_29 457 3492)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_29 457 3492 (by decide +kernel))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_28 710 3238) (Block.part data22_29 0 457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 710 3238 (by decide +kernel)) (Block.ok.part holds22_29 0 457 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_27 945 3003) (Block.part data22_28 0 710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 945 3003 (by decide +kernel)) (Block.ok.part holds22_28 0 710 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_26 1439 2509) (Block.part data22_27 0 945))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 1439 2509 (by decide +kernel)) (Block.ok.part holds22_27 0 945 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_25 2023 1925) (Block.part data22_26 0 1439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 2023 1925 (by decide +kernel)) (Block.ok.part holds22_26 0 1439 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_24 2679 1269) (Block.part data22_25 0 2023))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 2679 1269 (by decide +kernel)) (Block.ok.part holds22_25 0 2023 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_23 3370 578) (Block.part data22_24 0 2679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 3370 578 (by decide +kernel)) (Block.ok.part holds22_24 0 2679 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.part data22_23 188 3182)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_23 188 3182 (by decide +kernel))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_22 1050 2898) (Block.part data22_23 0 188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 1050 2898 (by decide +kernel)) (Block.ok.part holds22_23 0 188 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_21 1961 1987) (Block.part data22_22 0 1050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 1961 1987 (by decide +kernel)) (Block.ok.part holds22_22 0 1050 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_20 2823 1125) (Block.part data22_21 0 1961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 2823 1125 (by decide +kernel)) (Block.ok.part holds22_21 0 1961 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_19 3669 280) (Block.part data22_20 0 2823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 3669 280 (by decide +kernel)) (Block.ok.part holds22_20 0 2823 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.part data22_19 537 3132)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_19 537 3132 (by decide +kernel))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_18 1416 2532) (Block.part data22_19 0 537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 1416 2532 (by decide +kernel)) (Block.ok.part holds22_19 0 537 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_17 2356 1592) (Block.part data22_18 0 1416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 2356 1592 (by decide +kernel)) (Block.ok.part holds22_18 0 1416 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_16 3030 918) (Block.part data22_17 0 2356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 3030 918 (by decide +kernel)) (Block.ok.part holds22_17 0 2356 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_15 3560 388) (Block.part data22_16 0 3030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 3560 388 (by decide +kernel)) (Block.ok.part holds22_16 0 3030 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.part data22_15 246 3314)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_15 246 3314 (by decide +kernel))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_14 954 2994) (Block.part data22_15 0 246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 954 2994 (by decide +kernel)) (Block.ok.part holds22_15 0 246 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_13 1598 2350) (Block.part data22_14 0 954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 1598 2350 (by decide +kernel)) (Block.ok.part holds22_14 0 954 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_12 2336 1612) (Block.part data22_13 0 1598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 2336 1612 (by decide +kernel)) (Block.ok.part holds22_13 0 1598 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_11 2994 954) (Block.part data22_12 0 2336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 2994 954 (by decide +kernel)) (Block.ok.part holds22_12 0 2336 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_10 3550 398) (Block.part data22_11 0 2994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 3550 398 (by decide +kernel)) (Block.ok.part holds22_11 0 2994 (by decide +kernel)))
