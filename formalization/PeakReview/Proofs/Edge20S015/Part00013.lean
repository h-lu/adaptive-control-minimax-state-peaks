module

public import PeakReview.Proofs.Edge20S015.Part00006

/-! Terminal root 20. The kernel checks every transition on 163,887 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S015
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 1749 2199) (Block.part data22_6 0 625))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1749 2199 (by decide +kernel)) (Block.ok.part holds22_6 0 625 (by decide +kernel)))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_4 3302 645) (Block.part data22_5 0 1749))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3302 645 (by decide +kernel)) (Block.ok.part holds22_5 0 1749 (by decide +kernel)))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.part data22_4 581 2721)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 581 2721 (by decide +kernel))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 1513 2434) (Block.part data22_4 0 581))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1513 2434 (by decide +kernel)) (Block.ok.part holds22_4 0 581 (by decide +kernel)))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 2616 1332) (Block.part data22_3 0 1513))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2616 1332 (by decide +kernel)) (Block.ok.part holds22_3 0 1513 (by decide +kernel)))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 3945 2) (Block.part data22_2 0 2616))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3945 2 (by decide +kernel)) (Block.ok.part holds22_2 0 2616 (by decide +kernel)))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.part data22_1 1308 2637)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 1308 2637 (by decide +kernel))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2626 1321) (Block.part data22_1 0 1308))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2626 1321 (by decide +kernel)) (Block.ok.part holds22_1 0 1308 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2626)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2626 (by decide +kernel))

theorem holds20_26 : Block.ok 20 data20_26 :=
  Block.pass (b := (Block.part data21_17 1309 2540)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_17 1309 2540 (by decide +kernel))

theorem holds20_25 : Block.ok 20 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_16 2668 1180) (Block.part data21_17 0 1309))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 2668 1180 (by decide +kernel)) (Block.ok.part holds21_17 0 1309 (by decide +kernel)))

theorem holds20_24 : Block.ok 20 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_15 3727 121) (Block.part data21_16 0 2668))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 3727 121 (by decide +kernel)) (Block.ok.part holds21_16 0 2668 (by decide +kernel)))

theorem holds20_23 : Block.ok 20 data20_23 :=
  Block.pass (b := (Block.part data21_15 745 2982)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_15 745 2982 (by decide +kernel))

theorem holds20_22 : Block.ok 20 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_14 1549 2300) (Block.part data21_15 0 745))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1549 2300 (by decide +kernel)) (Block.ok.part holds21_15 0 745 (by decide +kernel)))

theorem holds20_21 : Block.ok 20 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_13 2491 1357) (Block.part data21_14 0 1549))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2491 1357 (by decide +kernel)) (Block.ok.part holds21_14 0 1549 (by decide +kernel)))

theorem holds20_20 : Block.ok 20 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_12 3600 248) (Block.part data21_13 0 2491))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3600 248 (by decide +kernel)) (Block.ok.part holds21_13 0 2491 (by decide +kernel)))

theorem holds20_19 : Block.ok 20 data20_19 :=
  Block.pass (b := (Block.part data21_12 1106 2494)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_12 1106 2494 (by decide +kernel))

theorem holds20_18 : Block.ok 20 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_11 2791 1058) (Block.part data21_12 0 1106))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2791 1058 (by decide +kernel)) (Block.ok.part holds21_12 0 1106 (by decide +kernel)))

theorem holds20_17 : Block.ok 20 data20_17 :=
  Block.pass (b := (Block.part data21_11 527 2264)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_11 527 2264 (by decide +kernel))

theorem holds20_16 : Block.ok 20 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_10 1863 1985) (Block.part data21_11 0 527))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 1863 1985 (by decide +kernel)) (Block.ok.part holds21_11 0 527 (by decide +kernel)))

theorem holds20_15 : Block.ok 20 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_9 3352 496) (Block.part data21_10 0 1863))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3352 496 (by decide +kernel)) (Block.ok.part holds21_10 0 1863 (by decide +kernel)))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.part data21_9 795 2557)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 795 2557 (by decide +kernel))

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_8 1988 1861) (Block.part data21_9 0 795))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1988 1861 (by decide +kernel)) (Block.ok.part holds21_9 0 795 (by decide +kernel)))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_7 3422 426) (Block.part data21_8 0 1988))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 3422 426 (by decide +kernel)) (Block.ok.part holds21_8 0 1988 (by decide +kernel)))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.part data21_7 845 2577)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_7 845 2577 (by decide +kernel))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_6 1944 1904) (Block.part data21_7 0 845))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1944 1904 (by decide +kernel)) (Block.ok.part holds21_7 0 845 (by decide +kernel)))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_5 3149 700) (Block.part data21_6 0 1944))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3149 700 (by decide +kernel)) (Block.ok.part holds21_6 0 1944 (by decide +kernel)))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.part data21_5 348 2801)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 348 2801 (by decide +kernel))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_4 1525 2323) (Block.part data21_5 0 348))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1525 2323 (by decide +kernel)) (Block.ok.part holds21_5 0 348 (by decide +kernel)))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_3 3096 752) (Block.part data21_4 0 1525))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3096 752 (by decide +kernel)) (Block.ok.part holds21_4 0 1525 (by decide +kernel)))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.part data21_3 822 2274)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 822 2274 (by decide +kernel))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 2217 1632) (Block.part data21_3 0 822))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2217 1632 (by decide +kernel)) (Block.ok.part holds21_3 0 822 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 3702 146) (Block.part data21_2 0 2217))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3702 146 (by decide +kernel)) (Block.ok.part holds21_2 0 2217 (by decide +kernel)))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.part data21_1 1175 2527)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 1175 2527 (by decide +kernel))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2442 1406) (Block.part data21_1 0 1175))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2442 1406 (by decide +kernel)) (Block.ok.part holds21_1 0 1175 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2442)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2442 (by decide +kernel))

theorem holds19_40 : Block.ok 20 data19_40 :=
  Block.pass (b := (Block.part data20_26 1313 2579)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_26 1313 2579 (by decide +kernel))

theorem holds19_39 : Block.ok 20 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_25 2724 1167) (Block.part data20_26 0 1313))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 2724 1167 (by decide +kernel)) (Block.ok.part holds20_26 0 1313 (by decide +kernel)))

theorem holds19_38 : Block.ok 20 data19_38 :=
  Block.pass (b := (Block.part data20_25 171 2553)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_25 171 2553 (by decide +kernel))

theorem holds19_37 : Block.ok 20 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_24 1593 2299) (Block.part data20_25 0 171))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 1593 2299 (by decide +kernel)) (Block.ok.part holds20_25 0 171 (by decide +kernel)))

theorem holds19_36 : Block.ok 20 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_23 2767 1124) (Block.part data20_24 0 1593))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 2767 1124 (by decide +kernel)) (Block.ok.part holds20_24 0 1593 (by decide +kernel)))

theorem holds19_35 : Block.ok 20 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_22 3738 154) (Block.part data20_23 0 2767))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 3738 154 (by decide +kernel)) (Block.ok.part holds20_23 0 2767 (by decide +kernel)))
