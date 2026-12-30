module

public import PeakReview.Proofs.Edge20S006.Part00006

/-! Terminal root 20. The kernel checks every transition on 163,394 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_14 : Block.ok 20 data23_14 :=
  Block.pass (b := (Block.part data24_11 1526 2457)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_11 1526 2457 (by decide +kernel))

theorem holds23_13 : Block.ok 20 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_10 3209 774) (Block.part data24_11 0 1526))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 3209 774 (by decide +kernel)) (Block.ok.part holds24_11 0 1526 (by decide +kernel)))

theorem holds23_12 : Block.ok 20 data23_12 :=
  Block.pass (b := (Block.part data24_10 774 2435)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_10 774 2435 (by decide +kernel))

theorem holds23_11 : Block.ok 20 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_9 1771 2212) (Block.part data24_10 0 774))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 1771 2212 (by decide +kernel)) (Block.ok.part holds24_10 0 774 (by decide +kernel)))

theorem holds23_10 : Block.ok 20 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_8 2341 1641) (Block.part data24_9 0 1771))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 2341 1641 (by decide +kernel)) (Block.ok.part holds24_9 0 1771 (by decide +kernel)))

theorem holds23_9 : Block.ok 20 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_7 2749 1234) (Block.part data24_8 0 2341))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 2749 1234 (by decide +kernel)) (Block.ok.part holds24_8 0 2341 (by decide +kernel)))

theorem holds23_8 : Block.ok 20 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_6 3149 834) (Block.part data24_7 0 2749))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 3149 834 (by decide +kernel)) (Block.ok.part holds24_7 0 2749 (by decide +kernel)))

theorem holds23_7 : Block.ok 20 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_5 3715 268) (Block.part data24_6 0 3149))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 3715 268 (by decide +kernel)) (Block.ok.part holds24_6 0 3149 (by decide +kernel)))

theorem holds23_6 : Block.ok 20 data23_6 :=
  Block.pass (b := (Block.part data24_5 291 3424)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_5 291 3424 (by decide +kernel))

theorem holds23_5 : Block.ok 20 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 988 2994) (Block.part data24_5 0 291))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 988 2994 (by decide +kernel)) (Block.ok.part holds24_5 0 291 (by decide +kernel)))

theorem holds23_4 : Block.ok 20 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 1490 2493) (Block.part data24_4 0 988))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1490 2493 (by decide +kernel)) (Block.ok.part holds24_4 0 988 (by decide +kernel)))

theorem holds23_3 : Block.ok 20 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 1863 2120) (Block.part data24_3 0 1490))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1863 2120 (by decide +kernel)) (Block.ok.part holds24_3 0 1490 (by decide +kernel)))

theorem holds23_2 : Block.ok 20 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 2254 1729) (Block.part data24_2 0 1863))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2254 1729 (by decide +kernel)) (Block.ok.part holds24_2 0 1863 (by decide +kernel)))

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3306 676) (Block.part data24_1 0 2254))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3306 676 (by decide +kernel)) (Block.ok.part holds24_1 0 2254 (by decide +kernel)))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3306)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3306 (by decide +kernel))

theorem holds22_16 : Block.ok 20 data22_16 :=
  Block.pass (b := (Block.part data23_14 800 2986)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_14 800 2986 (by decide +kernel))

theorem holds22_15 : Block.ok 20 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_13 1795 1991) (Block.part data23_14 0 800))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 1795 1991 (by decide +kernel)) (Block.ok.part holds23_14 0 800 (by decide +kernel)))

theorem holds22_14 : Block.ok 20 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_12 2787 999) (Block.part data23_13 0 1795))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 2787 999 (by decide +kernel)) (Block.ok.part holds23_13 0 1795 (by decide +kernel)))

theorem holds22_13 : Block.ok 20 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_11 3436 350) (Block.part data23_12 0 2787))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 3436 350 (by decide +kernel)) (Block.ok.part holds23_12 0 2787 (by decide +kernel)))

theorem holds22_12 : Block.ok 20 data22_12 :=
  Block.pass (b := (Block.part data23_11 75 3361)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_11 75 3361 (by decide +kernel))

theorem holds22_11 : Block.ok 20 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_10 341 3445) (Block.part data23_11 0 75))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 341 3445 (by decide +kernel)) (Block.ok.part holds23_11 0 75 (by decide +kernel)))

theorem holds22_10 : Block.ok 20 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_9 417 3369) (Block.part data23_10 0 341))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 417 3369 (by decide +kernel)) (Block.ok.part holds23_10 0 341 (by decide +kernel)))

theorem holds22_9 : Block.ok 20 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_8 515 3271) (Block.part data23_9 0 417))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 515 3271 (by decide +kernel)) (Block.ok.part holds23_9 0 417 (by decide +kernel)))

theorem holds22_8 : Block.ok 20 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_7 513 3273) (Block.part data23_8 0 515))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 513 3273 (by decide +kernel)) (Block.ok.part holds23_8 0 515 (by decide +kernel)))

theorem holds22_7 : Block.ok 20 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 564 3222) (Block.part data23_7 0 513))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 564 3222 (by decide +kernel)) (Block.ok.part holds23_7 0 513 (by decide +kernel)))

theorem holds22_6 : Block.ok 20 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 761 3025) (Block.part data23_6 0 564))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 761 3025 (by decide +kernel)) (Block.ok.part holds23_6 0 564 (by decide +kernel)))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 1153 2633) (Block.part data23_5 0 761))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1153 2633 (by decide +kernel)) (Block.ok.part holds23_5 0 761 (by decide +kernel)))

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 1358 2428) (Block.part data23_4 0 1153))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 1358 2428 (by decide +kernel)) (Block.ok.part holds23_4 0 1153 (by decide +kernel)))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 1766 2020) (Block.part data23_3 0 1358))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 1766 2020 (by decide +kernel)) (Block.ok.part holds23_3 0 1358 (by decide +kernel)))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 2288 1498) (Block.part data23_2 0 1766))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2288 1498 (by decide +kernel)) (Block.ok.part holds23_2 0 1766 (by decide +kernel)))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3148 638) (Block.part data23_1 0 2288))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3148 638 (by decide +kernel)) (Block.ok.part holds23_1 0 2288 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3148)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3148 (by decide +kernel))

theorem holds21_18 : Block.ok 20 data21_18 :=
  Block.pass (b := (Block.part data22_16 682 3221)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_16 682 3221 (by decide +kernel))

theorem holds21_17 : Block.ok 20 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_15 1366 2537) (Block.part data22_16 0 682))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 1366 2537 (by decide +kernel)) (Block.ok.part holds22_16 0 682 (by decide +kernel)))

theorem holds21_16 : Block.ok 20 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_14 2464 1438) (Block.part data22_15 0 1366))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 2464 1438 (by decide +kernel)) (Block.ok.part holds22_15 0 1366 (by decide +kernel)))

theorem holds21_15 : Block.ok 20 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_13 3755 148) (Block.part data22_14 0 2464))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 3755 148 (by decide +kernel)) (Block.ok.part holds22_14 0 2464 (by decide +kernel)))

theorem holds21_14 : Block.ok 20 data21_14 :=
  Block.pass (b := (Block.part data22_13 862 2893)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_13 862 2893 (by decide +kernel))

theorem holds21_13 : Block.ok 20 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_12 1243 2659) (Block.part data22_13 0 862))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 1243 2659 (by decide +kernel)) (Block.ok.part holds22_13 0 862 (by decide +kernel)))

theorem holds21_12 : Block.ok 20 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_11 1410 2493) (Block.part data22_12 0 1243))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 1410 2493 (by decide +kernel)) (Block.ok.part holds22_12 0 1243 (by decide +kernel)))

theorem holds21_11 : Block.ok 20 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_10 1393 2509) (Block.part data22_11 0 1410))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1393 2509 (by decide +kernel)) (Block.ok.part holds22_11 0 1410 (by decide +kernel)))

theorem holds21_10 : Block.ok 20 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_9 1316 2587) (Block.part data22_10 0 1393))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1316 2587 (by decide +kernel)) (Block.ok.part holds22_10 0 1393 (by decide +kernel)))

theorem holds21_9 : Block.ok 20 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_8 1207 2695) (Block.part data22_9 0 1316))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1207 2695 (by decide +kernel)) (Block.ok.part holds22_9 0 1316 (by decide +kernel)))
