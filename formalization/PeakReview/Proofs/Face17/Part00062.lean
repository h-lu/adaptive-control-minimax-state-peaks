module

public import PeakReview.Proofs.Face17.Part00055

/-! Terminal root 17. The kernel checks every transition on 147,299 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face17
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_9 : Block.ok 17 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_9 2959 539) (Block.part data25_10 0 3017))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 2959 539 (by decide +kernel)) (Block.ok.part holds25_10 0 3017 (by decide +kernel)))

theorem holds24_8 : Block.ok 17 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_8 2675 823) (Block.part data25_9 0 2959))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 2675 823 (by decide +kernel)) (Block.ok.part holds25_9 0 2959 (by decide +kernel)))

theorem holds24_7 : Block.ok 17 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_7 2385 1113) (Block.part data25_8 0 2675))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 2385 1113 (by decide +kernel)) (Block.ok.part holds25_8 0 2675 (by decide +kernel)))

theorem holds24_6 : Block.ok 17 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_6 2115 1383) (Block.part data25_7 0 2385))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 2115 1383 (by decide +kernel)) (Block.ok.part holds25_7 0 2385 (by decide +kernel)))

theorem holds24_5 : Block.ok 17 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_5 1699 1799) (Block.part data25_6 0 2115))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 1699 1799 (by decide +kernel)) (Block.ok.part holds25_6 0 2115 (by decide +kernel)))

theorem holds24_4 : Block.ok 17 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_4 1214 2284) (Block.part data25_5 0 1699))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 1214 2284 (by decide +kernel)) (Block.ok.part holds25_5 0 1699 (by decide +kernel)))

theorem holds24_3 : Block.ok 17 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_3 914 2584) (Block.part data25_4 0 1214))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 914 2584 (by decide +kernel)) (Block.ok.part holds25_4 0 1214 (by decide +kernel)))

theorem holds24_2 : Block.ok 17 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 677 2821) (Block.part data25_3 0 914))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 677 2821 (by decide +kernel)) (Block.ok.part holds25_3 0 914 (by decide +kernel)))

theorem holds24_1 : Block.ok 17 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 502 2996) (Block.part data25_2 0 677))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 502 2996 (by decide +kernel)) (Block.ok.part holds25_2 0 677 (by decide +kernel)))

theorem holds24_0 : Block.ok 17 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 502))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 502 (by decide +kernel)))

theorem holds23_24 : Block.ok 17 data23_24 :=
  Block.pass (b := (Block.part data24_24 387 3088)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_24 387 3088 (by decide +kernel))

theorem holds23_23 : Block.ok 17 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_23 565 2910) (Block.part data24_24 0 387))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 565 2910 (by decide +kernel)) (Block.ok.part holds24_24 0 387 (by decide +kernel)))

theorem holds23_22 : Block.ok 17 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_22 661 2814) (Block.part data24_23 0 565))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 661 2814 (by decide +kernel)) (Block.ok.part holds24_23 0 565 (by decide +kernel)))

theorem holds23_21 : Block.ok 17 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_21 739 2736) (Block.part data24_22 0 661))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 739 2736 (by decide +kernel)) (Block.ok.part holds24_22 0 661 (by decide +kernel)))

theorem holds23_20 : Block.ok 17 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_20 748 2726) (Block.part data24_21 0 739))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 748 2726 (by decide +kernel)) (Block.ok.part holds24_21 0 739 (by decide +kernel)))

theorem holds23_19 : Block.ok 17 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_19 890 2585) (Block.part data24_20 0 748))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 890 2585 (by decide +kernel)) (Block.ok.part holds24_20 0 748 (by decide +kernel)))

theorem holds23_18 : Block.ok 17 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_18 1063 2412) (Block.part data24_19 0 890))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 1063 2412 (by decide +kernel)) (Block.ok.part holds24_19 0 890 (by decide +kernel)))

theorem holds23_17 : Block.ok 17 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_17 1327 2148) (Block.part data24_18 0 1063))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 1327 2148 (by decide +kernel)) (Block.ok.part holds24_18 0 1063 (by decide +kernel)))

theorem holds23_16 : Block.ok 17 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_16 1438 2037) (Block.part data24_17 0 1327))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 1438 2037 (by decide +kernel)) (Block.ok.part holds24_17 0 1327 (by decide +kernel)))

theorem holds23_15 : Block.ok 17 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_15 1398 2076) (Block.part data24_16 0 1438))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 1398 2076 (by decide +kernel)) (Block.ok.part holds24_16 0 1438 (by decide +kernel)))

theorem holds23_14 : Block.ok 17 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_14 1194 2281) (Block.part data24_15 0 1398))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 1194 2281 (by decide +kernel)) (Block.ok.part holds24_15 0 1398 (by decide +kernel)))

theorem holds23_13 : Block.ok 17 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_13 1000 2475) (Block.part data24_14 0 1194))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 1000 2475 (by decide +kernel)) (Block.ok.part holds24_14 0 1194 (by decide +kernel)))

theorem holds23_12 : Block.ok 17 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_12 892 2583) (Block.part data24_13 0 1000))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 892 2583 (by decide +kernel)) (Block.ok.part holds24_13 0 1000 (by decide +kernel)))

theorem holds23_11 : Block.ok 17 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_11 710 2765) (Block.part data24_12 0 892))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 710 2765 (by decide +kernel)) (Block.ok.part holds24_12 0 892 (by decide +kernel)))

theorem holds23_10 : Block.ok 17 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_10 739 2735) (Block.part data24_11 0 710))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 739 2735 (by decide +kernel)) (Block.ok.part holds24_11 0 710 (by decide +kernel)))

theorem holds23_9 : Block.ok 17 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_9 890 2585) (Block.part data24_10 0 739))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 890 2585 (by decide +kernel)) (Block.ok.part holds24_10 0 739 (by decide +kernel)))

theorem holds23_8 : Block.ok 17 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_8 896 2579) (Block.part data24_9 0 890))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 896 2579 (by decide +kernel)) (Block.ok.part holds24_9 0 890 (by decide +kernel)))

theorem holds23_7 : Block.ok 17 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_7 862 2613) (Block.part data24_8 0 896))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 862 2613 (by decide +kernel)) (Block.ok.part holds24_8 0 896 (by decide +kernel)))

theorem holds23_6 : Block.ok 17 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_6 702 2773) (Block.part data24_7 0 862))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 702 2773 (by decide +kernel)) (Block.ok.part holds24_7 0 862 (by decide +kernel)))

theorem holds23_5 : Block.ok 17 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_5 515 2959) (Block.part data24_6 0 702))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 515 2959 (by decide +kernel)) (Block.ok.part holds24_6 0 702 (by decide +kernel)))

theorem holds23_4 : Block.ok 17 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_4 328 3147) (Block.part data24_5 0 515))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 328 3147 (by decide +kernel)) (Block.ok.part holds24_5 0 515 (by decide +kernel)))

theorem holds23_3 : Block.ok 17 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 171 3304) (Block.part data24_4 0 328))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 171 3304 (by decide +kernel)) (Block.ok.part holds24_4 0 328 (by decide +kernel)))

theorem holds23_2 : Block.ok 17 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_2 67 3408) (Block.part data24_3 0 171))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 67 3408 (by decide +kernel)) (Block.ok.part holds24_3 0 171 (by decide +kernel)))

theorem holds23_1 : Block.ok 17 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 62 3413) (Block.part data24_2 0 67))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 62 3413 (by decide +kernel)) (Block.ok.part holds24_2 0 67 (by decide +kernel)))

theorem holds23_0 : Block.ok 17 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 62))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 62 (by decide +kernel)))

theorem holds22_25 : Block.ok 17 data22_25 :=
  Block.pass (b := (Block.part data23_24 512 3003)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_24 512 3003 (by decide +kernel))

theorem holds22_24 : Block.ok 17 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_23 842 2673) (Block.part data23_24 0 512))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 842 2673 (by decide +kernel)) (Block.ok.part holds23_24 0 512 (by decide +kernel)))

theorem holds22_23 : Block.ok 17 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_22 1069 2445) (Block.part data23_23 0 842))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 1069 2445 (by decide +kernel)) (Block.ok.part holds23_23 0 842 (by decide +kernel)))

theorem holds22_22 : Block.ok 17 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_21 1155 2360) (Block.part data23_22 0 1069))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 1155 2360 (by decide +kernel)) (Block.ok.part holds23_22 0 1069 (by decide +kernel)))

theorem holds22_21 : Block.ok 17 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_20 1233 2281) (Block.part data23_21 0 1155))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 1233 2281 (by decide +kernel)) (Block.ok.part holds23_21 0 1155 (by decide +kernel)))

theorem holds22_20 : Block.ok 17 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_19 1254 2261) (Block.part data23_20 0 1233))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 1254 2261 (by decide +kernel)) (Block.ok.part holds23_20 0 1233 (by decide +kernel)))

theorem holds22_19 : Block.ok 17 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_18 1348 2166) (Block.part data23_19 0 1254))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 1348 2166 (by decide +kernel)) (Block.ok.part holds23_19 0 1254 (by decide +kernel)))
