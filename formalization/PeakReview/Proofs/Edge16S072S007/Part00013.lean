module

public import PeakReview.Proofs.Edge16S072S007.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,083 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.part data8_9 2260 1692)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_9 2260 1692 (by decide +kernel))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.part data8_9 505 1755)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_9 505 1755 (by decide +kernel))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_8 2577 1414) (Block.part data8_9 0 505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 2577 1414 (by decide +kernel)) (Block.ok.part holds8_9 0 505 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.part data8_8 545 2032)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_8 545 2032 (by decide +kernel))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_7 2455 1536) (Block.part data8_8 0 545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 2455 1536 (by decide +kernel)) (Block.ok.part holds8_8 0 545 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.part data8_7 388 2067)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_7 388 2067 (by decide +kernel))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_6 2395 1596) (Block.part data8_7 0 388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2395 1596 (by decide +kernel)) (Block.ok.part holds8_7 0 388 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.part data8_6 354 2041)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 354 2041 (by decide +kernel))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_5 2386 1605) (Block.part data8_6 0 354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2386 1605 (by decide +kernel)) (Block.ok.part holds8_6 0 354 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.part data8_5 441 1945)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_5 441 1945 (by decide +kernel))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_4 2482 1509) (Block.part data8_5 0 441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2482 1509 (by decide +kernel)) (Block.ok.part holds8_5 0 441 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_4 581 1901)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 581 1901 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_3 2624 1367) (Block.part data8_4 0 581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2624 1367 (by decide +kernel)) (Block.ok.part holds8_4 0 581 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.part data8_3 674 1950)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 674 1950 (by decide +kernel))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_2 2706 1285) (Block.part data8_3 0 674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2706 1285 (by decide +kernel)) (Block.ok.part holds8_3 0 674 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_2 738 1968)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 738 1968 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 2508 1483) (Block.part data8_2 0 738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2508 1483 (by decide +kernel)) (Block.ok.part holds8_2 0 738 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 263 2245)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 263 2245 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2127 1864) (Block.part data8_1 0 263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2127 1864 (by decide +kernel)) (Block.ok.part holds8_1 0 263 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2127)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2127 (by decide +kernel))

theorem holds6_32 : Block.ok 16 data6_32 :=
  Block.pass (b := (Block.part data7_26 340 3687)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_26 340 3687 (by decide +kernel))

theorem holds6_31 : Block.ok 16 data6_31 :=
  Block.pass (b := (Block.add (Block.part data7_25 596 3430) (Block.part data7_26 0 340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 596 3430 (by decide +kernel)) (Block.ok.part holds7_26 0 340 (by decide +kernel)))

theorem holds6_30 : Block.ok 16 data6_30 :=
  Block.pass (b := (Block.add (Block.part data7_24 841 3185) (Block.part data7_25 0 596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 841 3185 (by decide +kernel)) (Block.ok.part holds7_25 0 596 (by decide +kernel)))

theorem holds6_29 : Block.ok 16 data6_29 :=
  Block.pass (b := (Block.add (Block.part data7_23 966 3060) (Block.part data7_24 0 841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 966 3060 (by decide +kernel)) (Block.ok.part holds7_24 0 841 (by decide +kernel)))

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_22 1135 2891) (Block.part data7_23 0 966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 1135 2891 (by decide +kernel)) (Block.ok.part holds7_23 0 966 (by decide +kernel)))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_21 1690 2336) (Block.part data7_22 0 1135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 1690 2336 (by decide +kernel)) (Block.ok.part holds7_22 0 1135 (by decide +kernel)))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_20 2279 1747) (Block.part data7_21 0 1690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 2279 1747 (by decide +kernel)) (Block.ok.part holds7_21 0 1690 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_19 2968 1058) (Block.part data7_20 0 2279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 2968 1058 (by decide +kernel)) (Block.ok.part holds7_20 0 2279 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_18 3648 378) (Block.part data7_19 0 2968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 3648 378 (by decide +kernel)) (Block.ok.part holds7_19 0 2968 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.part data7_18 238 3410)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_18 238 3410 (by decide +kernel))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_17 958 3068) (Block.part data7_18 0 238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 958 3068 (by decide +kernel)) (Block.ok.part holds7_18 0 238 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_16 1894 2132) (Block.part data7_17 0 958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 1894 2132 (by decide +kernel)) (Block.ok.part holds7_17 0 958 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_15 2751 1275) (Block.part data7_16 0 1894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 2751 1275 (by decide +kernel)) (Block.ok.part holds7_16 0 1894 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_14 3751 275) (Block.part data7_15 0 2751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 3751 275 (by decide +kernel)) (Block.ok.part holds7_15 0 2751 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.part data7_14 553 3198)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_14 553 3198 (by decide +kernel))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_13 1219 2807) (Block.part data7_14 0 553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 1219 2807 (by decide +kernel)) (Block.ok.part holds7_14 0 553 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_12 1841 2185) (Block.part data7_13 0 1219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1841 2185 (by decide +kernel)) (Block.ok.part holds7_13 0 1219 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_11 2637 1389) (Block.part data7_12 0 1841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 2637 1389 (by decide +kernel)) (Block.ok.part holds7_12 0 1841 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_10 3478 548) (Block.part data7_11 0 2637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 3478 548 (by decide +kernel)) (Block.ok.part holds7_11 0 2637 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.part data7_10 428 3050)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_10 428 3050 (by decide +kernel))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_9 1488 2538) (Block.part data7_10 0 428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 1488 2538 (by decide +kernel)) (Block.ok.part holds7_10 0 428 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_8 2624 1402) (Block.part data7_9 0 1488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2624 1402 (by decide +kernel)) (Block.ok.part holds7_9 0 1488 (by decide +kernel)))
