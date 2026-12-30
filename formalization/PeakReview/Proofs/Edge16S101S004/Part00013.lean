module

public import PeakReview.Proofs.Edge16S101S004.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,117 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.part data9_13 281 3435)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_13 281 3435 (by decide +kernel))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_12 801 3198) (Block.part data9_13 0 281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 801 3198 (by decide +kernel)) (Block.ok.part holds9_13 0 281 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_11 1343 2655) (Block.part data9_12 0 801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 1343 2655 (by decide +kernel)) (Block.ok.part holds9_12 0 801 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_10 1936 2062) (Block.part data9_11 0 1343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 1936 2062 (by decide +kernel)) (Block.ok.part holds9_11 0 1343 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_9 2685 1314) (Block.part data9_10 0 1936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 2685 1314 (by decide +kernel)) (Block.ok.part holds9_10 0 1936 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_8 3468 530) (Block.part data9_9 0 2685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3468 530 (by decide +kernel)) (Block.ok.part holds9_9 0 2685 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.part data9_8 443 3025)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 443 3025 (by decide +kernel))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_7 1499 2500) (Block.part data9_8 0 443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1499 2500 (by decide +kernel)) (Block.ok.part holds9_8 0 443 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_6 2549 1449) (Block.part data9_7 0 1499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2549 1449 (by decide +kernel)) (Block.ok.part holds9_7 0 1499 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_5 3375 623) (Block.part data9_6 0 2549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 3375 623 (by decide +kernel)) (Block.ok.part holds9_6 0 2549 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_5 176 3199)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 176 3199 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 1026 2973) (Block.part data9_5 0 176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 1026 2973 (by decide +kernel)) (Block.ok.part holds9_5 0 176 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 1973 2025) (Block.part data9_4 0 1026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1973 2025 (by decide +kernel)) (Block.ok.part holds9_4 0 1026 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 2971 1028) (Block.part data9_3 0 1973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2971 1028 (by decide +kernel)) (Block.ok.part holds9_3 0 1973 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_2 174 2797)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 174 2797 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 1338 2660) (Block.part data9_2 0 174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1338 2660 (by decide +kernel)) (Block.ok.part holds9_2 0 174 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2548 1450) (Block.part data9_1 0 1338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2548 1450 (by decide +kernel)) (Block.ok.part holds9_1 0 1338 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2548)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2548 (by decide +kernel))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.part data8_21 371 3637)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_21 371 3637 (by decide +kernel))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_20 875 3133) (Block.part data8_21 0 371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 875 3133 (by decide +kernel)) (Block.ok.part holds8_21 0 371 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_19 1337 2670) (Block.part data8_20 0 875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 1337 2670 (by decide +kernel)) (Block.ok.part holds8_20 0 875 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_18 1855 2153) (Block.part data8_19 0 1337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 1855 2153 (by decide +kernel)) (Block.ok.part holds8_19 0 1337 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_17 2255 1753) (Block.part data8_18 0 1855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 2255 1753 (by decide +kernel)) (Block.ok.part holds8_18 0 1855 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_16 2552 1455) (Block.part data8_17 0 2255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 2552 1455 (by decide +kernel)) (Block.ok.part holds8_17 0 2255 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_15 2650 1358) (Block.part data8_16 0 2552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 2650 1358 (by decide +kernel)) (Block.ok.part holds8_16 0 2552 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_14 2668 1340) (Block.part data8_15 0 2650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2668 1340 (by decide +kernel)) (Block.ok.part holds8_15 0 2650 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_13 2683 1324) (Block.part data8_14 0 2668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 2683 1324 (by decide +kernel)) (Block.ok.part holds8_14 0 2668 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_12 2854 1154) (Block.part data8_13 0 2683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 2854 1154 (by decide +kernel)) (Block.ok.part holds8_13 0 2683 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_11 3062 945) (Block.part data8_12 0 2854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 3062 945 (by decide +kernel)) (Block.ok.part holds8_12 0 2854 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_10 3417 591) (Block.part data8_11 0 3062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 3417 591 (by decide +kernel)) (Block.ok.part holds8_11 0 3062 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_9 3642 366) (Block.part data8_10 0 3417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 3642 366 (by decide +kernel)) (Block.ok.part holds8_10 0 3417 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_8 3975 32) (Block.part data8_9 0 3642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 3975 32 (by decide +kernel)) (Block.ok.part holds8_9 0 3642 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.part data8_8 126 3849)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_8 126 3849 (by decide +kernel))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_7 311 3697) (Block.part data8_8 0 126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 311 3697 (by decide +kernel)) (Block.ok.part holds8_8 0 126 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_6 662 3346) (Block.part data8_7 0 311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 662 3346 (by decide +kernel)) (Block.ok.part holds8_7 0 311 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 1146 2861) (Block.part data8_6 0 662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1146 2861 (by decide +kernel)) (Block.ok.part holds8_6 0 662 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 1429 2579) (Block.part data8_5 0 1146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1429 2579 (by decide +kernel)) (Block.ok.part holds8_5 0 1146 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 1885 2123) (Block.part data8_4 0 1429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 1885 2123 (by decide +kernel)) (Block.ok.part holds8_4 0 1429 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 2402 1605) (Block.part data8_3 0 1885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2402 1605 (by decide +kernel)) (Block.ok.part holds8_3 0 1885 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 2904 1104) (Block.part data8_2 0 2402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2904 1104 (by decide +kernel)) (Block.ok.part holds8_2 0 2402 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3390 617) (Block.part data8_1 0 2904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3390 617 (by decide +kernel)) (Block.ok.part holds8_1 0 2904 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3390)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3390 (by decide +kernel))
