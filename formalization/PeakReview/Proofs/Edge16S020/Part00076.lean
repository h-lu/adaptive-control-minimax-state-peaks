module

public import PeakReview.Proofs.Edge16S020.Part00069

/-! Terminal root 16. The kernel checks every transition on 167,753 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_35 126 3863) (Block.part data17_36 0 1630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 126 3863 (by decide +kernel)) (Block.ok.part holds17_36 0 1630 (by decide +kernel)))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_33 2486 1503) (Block.add data17_34 (Block.part data17_35 0 126)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 2486 1503 (by decide +kernel)) (Block.ok.add holds17_34 (Block.ok.part holds17_35 0 126 (by decide +kernel))))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_32 836 3153) (Block.part data17_33 0 2486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 836 3153 (by decide +kernel)) (Block.ok.part holds17_33 0 2486 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_30 3227 762) (Block.add data17_31 (Block.part data17_32 0 836)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 3227 762 (by decide +kernel)) (Block.ok.add holds17_31 (Block.ok.part holds17_32 0 836 (by decide +kernel))))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_29 1567 2422) (Block.part data17_30 0 3227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 1567 2422 (by decide +kernel)) (Block.ok.part holds17_30 0 3227 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_28 42 3947) (Block.part data17_29 0 1567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 42 3947 (by decide +kernel)) (Block.ok.part holds17_29 0 1567 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_26 2494 1495) (Block.add data17_27 (Block.part data17_28 0 42)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 2494 1495 (by decide +kernel)) (Block.ok.add holds17_27 (Block.ok.part holds17_28 0 42 (by decide +kernel))))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_25 790 3199) (Block.part data17_26 0 2494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 790 3199 (by decide +kernel)) (Block.ok.part holds17_26 0 2494 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 3198 791) (Block.add data17_24 (Block.part data17_25 0 790)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3198 791 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 790 (by decide +kernel))))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_22 1662 2328) (Block.part data17_23 0 3198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 1662 2328 (by decide +kernel)) (Block.ok.part holds17_23 0 3198 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_21 71 3918) (Block.part data17_22 0 1662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 71 3918 (by decide +kernel)) (Block.ok.part holds17_22 0 1662 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 2575 1414) (Block.add data17_20 (Block.part data17_21 0 71)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 2575 1414 (by decide +kernel)) (Block.ok.add holds17_20 (Block.ok.part holds17_21 0 71 (by decide +kernel))))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 1049 2940) (Block.part data17_19 0 2575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 1049 2940 (by decide +kernel)) (Block.ok.part holds17_19 0 2575 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 3544 445) (Block.add data17_17 (Block.part data17_18 0 1049)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3544 445 (by decide +kernel)) (Block.ok.add holds17_17 (Block.ok.part holds17_18 0 1049 (by decide +kernel))))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 2130 1859) (Block.part data17_16 0 3544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 2130 1859 (by decide +kernel)) (Block.ok.part holds17_16 0 3544 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 873 3116) (Block.part data17_15 0 2130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 873 3116 (by decide +kernel)) (Block.ok.part holds17_15 0 2130 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 3737 252) (Block.add data17_13 (Block.part data17_14 0 873)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3737 252 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 873 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 2563 1427) (Block.part data17_12 0 3737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2563 1427 (by decide +kernel)) (Block.ok.part holds17_12 0 3737 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 1155 2834) (Block.part data17_11 0 2563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1155 2834 (by decide +kernel)) (Block.ok.part holds17_11 0 2563 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 3896 93) (Block.add data17_9 (Block.part data17_10 0 1155)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3896 93 (by decide +kernel)) (Block.ok.add holds17_9 (Block.ok.part holds17_10 0 1155 (by decide +kernel))))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 2741 1248) (Block.part data17_8 0 3896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 2741 1248 (by decide +kernel)) (Block.ok.part holds17_8 0 3896 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 1539 2450) (Block.part data17_7 0 2741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1539 2450 (by decide +kernel)) (Block.ok.part holds17_7 0 2741 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 374 3615) (Block.part data17_6 0 1539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 374 3615 (by decide +kernel)) (Block.ok.part holds17_6 0 1539 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3346 643) (Block.add data17_4 (Block.part data17_5 0 374)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3346 643 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 374 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2252 1737) (Block.part data17_3 0 3346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2252 1737 (by decide +kernel)) (Block.ok.part holds17_3 0 3346 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1191 2798) (Block.part data17_2 0 2252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1191 2798 (by decide +kernel)) (Block.ok.part holds17_2 0 2252 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1191 (by decide +kernel)))

theorem holds15_24 : Block.ok 16 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_32 2550 1466) data16_33)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 2550 1466 (by decide +kernel)) holds16_33)

theorem holds15_23 : Block.ok 16 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_31 1035 2980) (Block.part data16_32 0 2550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 1035 2980 (by decide +kernel)) (Block.ok.part holds16_32 0 2550 (by decide +kernel)))

theorem holds15_22 : Block.ok 16 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_29 3442 574) (Block.add data16_30 (Block.part data16_31 0 1035)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 3442 574 (by decide +kernel)) (Block.ok.add holds16_30 (Block.ok.part holds16_31 0 1035 (by decide +kernel))))

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_28 1779 2236) (Block.part data16_29 0 3442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 1779 2236 (by decide +kernel)) (Block.ok.part holds16_29 0 3442 (by decide +kernel)))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_27 66 3950) (Block.part data16_28 0 1779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 66 3950 (by decide +kernel)) (Block.ok.part holds16_28 0 1779 (by decide +kernel)))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_25 2384 1632) (Block.add data16_26 (Block.part data16_27 0 66)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 2384 1632 (by decide +kernel)) (Block.ok.add holds16_26 (Block.ok.part holds16_27 0 66 (by decide +kernel))))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_24 794 3222) (Block.part data16_25 0 2384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 794 3222 (by decide +kernel)) (Block.ok.part holds16_25 0 2384 (by decide +kernel)))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_22 3068 948) (Block.add data16_23 (Block.part data16_24 0 794)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 3068 948 (by decide +kernel)) (Block.ok.add holds16_23 (Block.ok.part holds16_24 0 794 (by decide +kernel))))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_21 1472 2544) (Block.part data16_22 0 3068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 1472 2544 (by decide +kernel)) (Block.ok.part holds16_22 0 3068 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_19 3926 90) (Block.add data16_20 (Block.part data16_21 0 1472)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 3926 90 (by decide +kernel)) (Block.ok.add holds16_20 (Block.ok.part holds16_21 0 1472 (by decide +kernel))))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_18 2344 1671) (Block.part data16_19 0 3926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2344 1671 (by decide +kernel)) (Block.ok.part holds16_19 0 3926 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 833 3183) (Block.part data16_18 0 2344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 833 3183 (by decide +kernel)) (Block.ok.part holds16_18 0 2344 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_15 3351 664) (Block.add data16_16 (Block.part data16_17 0 833)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3351 664 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 833 (by decide +kernel))))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 1865 2151) (Block.part data16_15 0 3351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 1865 2151 (by decide +kernel)) (Block.ok.part holds16_15 0 3351 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 437 3578) (Block.part data16_14 0 1865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 437 3578 (by decide +kernel)) (Block.ok.part holds16_14 0 1865 (by decide +kernel)))
