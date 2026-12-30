module

public import PeakReview.Proofs.Face17.Part00006

/-! Terminal root 17. The kernel checks every transition on 151,161 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face17
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds36_8 : Block.ok 17 data36_8 :=
  Block.pass (b := (Block.add (Block.part data37_7 3256 104) (Block.part data37_8 0 2818))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_7 3256 104 (by decide +kernel)) (Block.ok.part holds37_8 0 2818 (by decide +kernel)))

theorem holds36_7 : Block.ok 17 data36_7 :=
  Block.pass (b := (Block.add (Block.part data37_6 3352 8) (Block.part data37_7 0 3256))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_6 3352 8 (by decide +kernel)) (Block.ok.part holds37_7 0 3256 (by decide +kernel)))

theorem holds36_6 : Block.ok 17 data36_6 :=
  Block.pass (b := (Block.add (Block.part data37_5 3290 70) (Block.part data37_6 0 3352))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_5 3290 70 (by decide +kernel)) (Block.ok.part holds37_6 0 3352 (by decide +kernel)))

theorem holds36_5 : Block.ok 17 data36_5 :=
  Block.pass (b := (Block.part data37_5 192 3098)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_5 192 3098 (by decide +kernel))

theorem holds36_4 : Block.ok 17 data36_4 :=
  Block.pass (b := (Block.add (Block.part data37_4 492 2868) (Block.part data37_5 0 192))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_4 492 2868 (by decide +kernel)) (Block.ok.part holds37_5 0 192 (by decide +kernel)))

theorem holds36_3 : Block.ok 17 data36_3 :=
  Block.pass (b := (Block.add (Block.part data37_3 374 2986) (Block.part data37_4 0 492))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_3 374 2986 (by decide +kernel)) (Block.ok.part holds37_4 0 492 (by decide +kernel)))

theorem holds36_2 : Block.ok 17 data36_2 :=
  Block.pass (b := (Block.add (Block.part data37_2 143 3217) (Block.part data37_3 0 374))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_2 143 3217 (by decide +kernel)) (Block.ok.part holds37_3 0 374 (by decide +kernel)))

theorem holds36_1 : Block.ok 17 data36_1 :=
  Block.pass (b := (Block.add (Block.part data37_0 3225 135) (Block.add data37_1 (Block.part data37_2 0 143)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_0 3225 135 (by decide +kernel)) (Block.ok.add holds37_1 (Block.ok.part holds37_2 0 143 (by decide +kernel))))

theorem holds36_0 : Block.ok 17 data36_0 :=
  Block.pass (b := (Block.part data37_0 0 3225)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_0 0 3225 (by decide +kernel))

theorem holds35_13 : Block.ok 17 data35_13 :=
  Block.pass (b := (Block.part data36_12 971 2540)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_12 971 2540 (by decide +kernel))

theorem holds35_12 : Block.ok 17 data35_12 :=
  Block.pass (b := (Block.add (Block.part data36_11 1490 2021) (Block.part data36_12 0 971))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_11 1490 2021 (by decide +kernel)) (Block.ok.part holds36_12 0 971 (by decide +kernel)))

theorem holds35_11 : Block.ok 17 data35_11 :=
  Block.pass (b := (Block.add (Block.part data36_10 2178 1333) (Block.part data36_11 0 1490))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_10 2178 1333 (by decide +kernel)) (Block.ok.part holds36_11 0 1490 (by decide +kernel)))

theorem holds35_10 : Block.ok 17 data35_10 :=
  Block.pass (b := (Block.add (Block.part data36_9 2735 776) (Block.part data36_10 0 2178))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_9 2735 776 (by decide +kernel)) (Block.ok.part holds36_10 0 2178 (by decide +kernel)))

theorem holds35_9 : Block.ok 17 data35_9 :=
  Block.pass (b := (Block.add (Block.part data36_8 3264 246) (Block.part data36_9 0 2735))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_8 3264 246 (by decide +kernel)) (Block.ok.part holds36_9 0 2735 (by decide +kernel)))

theorem holds35_8 : Block.ok 17 data35_8 :=
  Block.pass (b := (Block.add (Block.part data36_7 3446 65) (Block.part data36_8 0 3264))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_7 3446 65 (by decide +kernel)) (Block.ok.part holds36_8 0 3264 (by decide +kernel)))

theorem holds35_7 : Block.ok 17 data35_7 :=
  Block.pass (b := (Block.add (Block.part data36_6 3409 102) (Block.part data36_7 0 3446))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_6 3409 102 (by decide +kernel)) (Block.ok.part holds36_7 0 3446 (by decide +kernel)))

theorem holds35_6 : Block.ok 17 data35_6 :=
  Block.pass (b := (Block.add (Block.part data36_5 3219 292) (Block.part data36_6 0 3409))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_5 3219 292 (by decide +kernel)) (Block.ok.part holds36_6 0 3409 (by decide +kernel)))

theorem holds35_5 : Block.ok 17 data35_5 :=
  Block.pass (b := (Block.add (Block.part data36_4 3421 89) (Block.part data36_5 0 3219))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_4 3421 89 (by decide +kernel)) (Block.ok.part holds36_5 0 3219 (by decide +kernel)))

theorem holds35_4 : Block.ok 17 data35_4 :=
  Block.pass (b := (Block.part data36_4 336 3085)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_4 336 3085 (by decide +kernel))

theorem holds35_3 : Block.ok 17 data35_3 :=
  Block.pass (b := (Block.add (Block.part data36_3 329 3182) (Block.part data36_4 0 336))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_3 329 3182 (by decide +kernel)) (Block.ok.part holds36_4 0 336 (by decide +kernel)))

theorem holds35_2 : Block.ok 17 data35_2 :=
  Block.pass (b := (Block.add (Block.part data36_1 3484 27) (Block.add data36_2 (Block.part data36_3 0 329)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_1 3484 27 (by decide +kernel)) (Block.ok.add holds36_2 (Block.ok.part holds36_3 0 329 (by decide +kernel))))

theorem holds35_1 : Block.ok 17 data35_1 :=
  Block.pass (b := (Block.add (Block.part data36_0 3257 253) (Block.part data36_1 0 3484))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_0 3257 253 (by decide +kernel)) (Block.ok.part holds36_1 0 3484 (by decide +kernel)))

theorem holds35_0 : Block.ok 17 data35_0 :=
  Block.pass (b := (Block.part data36_0 0 3257)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_0 0 3257 (by decide +kernel))

theorem holds34_15 : Block.ok 17 data34_15 :=
  Block.pass (b := (Block.part data35_13 1090 2510)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_13 1090 2510 (by decide +kernel))

theorem holds34_14 : Block.ok 17 data34_14 :=
  Block.pass (b := (Block.add (Block.part data35_12 1808 1792) (Block.part data35_13 0 1090))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_12 1808 1792 (by decide +kernel)) (Block.ok.part holds35_13 0 1090 (by decide +kernel)))

theorem holds34_13 : Block.ok 17 data34_13 :=
  Block.pass (b := (Block.add (Block.part data35_11 2430 1169) (Block.part data35_12 0 1808))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_11 2430 1169 (by decide +kernel)) (Block.ok.part holds35_12 0 1808 (by decide +kernel)))

theorem holds34_12 : Block.ok 17 data34_12 :=
  Block.pass (b := (Block.add (Block.part data35_10 3223 377) (Block.part data35_11 0 2430))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_10 3223 377 (by decide +kernel)) (Block.ok.part holds35_11 0 2430 (by decide +kernel)))

theorem holds34_11 : Block.ok 17 data34_11 :=
  Block.pass (b := (Block.part data35_10 333 2890)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_10 333 2890 (by decide +kernel))

theorem holds34_10 : Block.ok 17 data34_10 :=
  Block.pass (b := (Block.add (Block.part data35_9 774 2825) (Block.part data35_10 0 333))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_9 774 2825 (by decide +kernel)) (Block.ok.part holds35_10 0 333 (by decide +kernel)))

theorem holds34_9 : Block.ok 17 data34_9 :=
  Block.pass (b := (Block.add (Block.part data35_8 1020 2580) (Block.part data35_9 0 774))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_8 1020 2580 (by decide +kernel)) (Block.ok.part holds35_9 0 774 (by decide +kernel)))

theorem holds34_8 : Block.ok 17 data34_8 :=
  Block.pass (b := (Block.add (Block.part data35_7 1269 2330) (Block.part data35_8 0 1020))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_7 1269 2330 (by decide +kernel)) (Block.ok.part holds35_8 0 1020 (by decide +kernel)))

theorem holds34_7 : Block.ok 17 data34_7 :=
  Block.pass (b := (Block.add (Block.part data35_6 1260 2340) (Block.part data35_7 0 1269))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_6 1260 2340 (by decide +kernel)) (Block.ok.part holds35_7 0 1269 (by decide +kernel)))

theorem holds34_6 : Block.ok 17 data34_6 :=
  Block.pass (b := (Block.add (Block.part data35_5 1490 2110) (Block.part data35_6 0 1260))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_5 1490 2110 (by decide +kernel)) (Block.ok.part holds35_6 0 1260 (by decide +kernel)))

theorem holds34_5 : Block.ok 17 data34_5 :=
  Block.pass (b := (Block.add (Block.part data35_4 2153 1446) (Block.part data35_5 0 1490))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_4 2153 1446 (by decide +kernel)) (Block.ok.part holds35_5 0 1490 (by decide +kernel)))

theorem holds34_4 : Block.ok 17 data34_4 :=
  Block.pass (b := (Block.add (Block.part data35_3 2675 925) (Block.part data35_4 0 2153))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_3 2675 925 (by decide +kernel)) (Block.ok.part holds35_4 0 2153 (by decide +kernel)))

theorem holds34_3 : Block.ok 17 data34_3 :=
  Block.pass (b := (Block.add (Block.part data35_2 2943 656) (Block.part data35_3 0 2675))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_2 2943 656 (by decide +kernel)) (Block.ok.part holds35_3 0 2675 (by decide +kernel)))

theorem holds34_2 : Block.ok 17 data34_2 :=
  Block.pass (b := (Block.add (Block.part data35_1 2928 672) (Block.part data35_2 0 2943))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_1 2928 672 (by decide +kernel)) (Block.ok.part holds35_2 0 2943 (by decide +kernel)))

theorem holds34_1 : Block.ok 17 data34_1 :=
  Block.pass (b := (Block.add (Block.part data35_0 3021 578) (Block.part data35_1 0 2928))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_0 3021 578 (by decide +kernel)) (Block.ok.part holds35_1 0 2928 (by decide +kernel)))

theorem holds34_0 : Block.ok 17 data34_0 :=
  Block.pass (b := (Block.part data35_0 0 3021)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_0 0 3021 (by decide +kernel))

theorem holds33_17 : Block.ok 17 data33_17 :=
  Block.pass (b := (Block.part data34_15 1000 2460)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_15 1000 2460 (by decide +kernel))

theorem holds33_16 : Block.ok 17 data33_16 :=
  Block.pass (b := (Block.add (Block.part data34_14 1680 1780) (Block.part data34_15 0 1000))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_14 1680 1780 (by decide +kernel)) (Block.ok.part holds34_15 0 1000 (by decide +kernel)))

theorem holds33_15 : Block.ok 17 data33_15 :=
  Block.pass (b := (Block.add (Block.part data34_13 2270 1189) (Block.part data34_14 0 1680))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_13 2270 1189 (by decide +kernel)) (Block.ok.part holds34_14 0 1680 (by decide +kernel)))

theorem holds33_14 : Block.ok 17 data33_14 :=
  Block.pass (b := (Block.add (Block.part data34_12 2670 790) (Block.part data34_13 0 2270))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_12 2670 790 (by decide +kernel)) (Block.ok.part holds34_13 0 2270 (by decide +kernel)))
