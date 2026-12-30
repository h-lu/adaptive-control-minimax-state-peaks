module

public import PeakReview.Proofs.Edge16S110S007.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,413 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_19 3171 856) (Block.part data7_20 0 3108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 3171 856 (by decide +kernel)) (Block.ok.part holds7_20 0 3108 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_18 3168 860) (Block.part data7_19 0 3171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 3168 860 (by decide +kernel)) (Block.ok.part holds7_19 0 3171 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_17 3207 820) (Block.part data7_18 0 3168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 3207 820 (by decide +kernel)) (Block.ok.part holds7_18 0 3168 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_16 3290 737) (Block.part data7_17 0 3207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 3290 737 (by decide +kernel)) (Block.ok.part holds7_17 0 3207 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_15 3286 741) (Block.part data7_16 0 3290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 3286 741 (by decide +kernel)) (Block.ok.part holds7_16 0 3290 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_14 3251 777) (Block.part data7_15 0 3286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 3251 777 (by decide +kernel)) (Block.ok.part holds7_15 0 3286 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_13 2918 1109) (Block.part data7_14 0 3251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 2918 1109 (by decide +kernel)) (Block.ok.part holds7_14 0 3251 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_12 2807 1220) (Block.part data7_13 0 2918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 2807 1220 (by decide +kernel)) (Block.ok.part holds7_13 0 2918 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_11 2575 1452) (Block.part data7_12 0 2807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 2575 1452 (by decide +kernel)) (Block.ok.part holds7_12 0 2807 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_10 2562 1465) (Block.part data7_11 0 2575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 2562 1465 (by decide +kernel)) (Block.ok.part holds7_11 0 2575 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_9 2440 1588) (Block.part data7_10 0 2562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 2440 1588 (by decide +kernel)) (Block.ok.part holds7_10 0 2562 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_8 2455 1572) (Block.part data7_9 0 2440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2455 1572 (by decide +kernel)) (Block.ok.part holds7_9 0 2440 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_7 2465 1562) (Block.part data7_8 0 2455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2465 1562 (by decide +kernel)) (Block.ok.part holds7_8 0 2455 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_6 2536 1491) (Block.part data7_7 0 2465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2536 1491 (by decide +kernel)) (Block.ok.part holds7_7 0 2465 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_5 2558 1469) (Block.part data7_6 0 2536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2558 1469 (by decide +kernel)) (Block.ok.part holds7_6 0 2536 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 2760 1268) (Block.part data7_5 0 2558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2760 1268 (by decide +kernel)) (Block.ok.part holds7_5 0 2558 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 2935 1092) (Block.part data7_4 0 2760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 2935 1092 (by decide +kernel)) (Block.ok.part holds7_4 0 2760 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 3070 957) (Block.part data7_3 0 2935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3070 957 (by decide +kernel)) (Block.ok.part holds7_3 0 2935 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 3191 836) (Block.part data7_2 0 3070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3191 836 (by decide +kernel)) (Block.ok.part holds7_2 0 3070 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3532 495) (Block.part data7_1 0 3191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3532 495 (by decide +kernel)) (Block.ok.part holds7_1 0 3191 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3532)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3532 (by decide +kernel))

theorem holds5_27 : Block.ok 16 data5_27 :=
  Block.pass (b := (Block.add (Block.part data6_31 3018 923) data6_32)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_31 3018 923 (by decide +kernel)) holds6_32)

theorem holds5_26 : Block.ok 16 data5_26 :=
  Block.pass (b := (Block.add (Block.part data6_30 2155 1786) (Block.part data6_31 0 3018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_30 2155 1786 (by decide +kernel)) (Block.ok.part holds6_31 0 3018 (by decide +kernel)))

theorem holds5_25 : Block.ok 16 data5_25 :=
  Block.pass (b := (Block.add (Block.part data6_29 1370 2571) (Block.part data6_30 0 2155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_29 1370 2571 (by decide +kernel)) (Block.ok.part holds6_30 0 2155 (by decide +kernel)))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_28 597 3344) (Block.part data6_29 0 1370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_28 597 3344 (by decide +kernel)) (Block.ok.part holds6_29 0 1370 (by decide +kernel)))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_26 3737 204) (Block.add data6_27 (Block.part data6_28 0 597)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_26 3737 204 (by decide +kernel)) (Block.ok.add holds6_27 (Block.ok.part holds6_28 0 597 (by decide +kernel))))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_25 2907 1034) (Block.part data6_26 0 3737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 2907 1034 (by decide +kernel)) (Block.ok.part holds6_26 0 3737 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_24 2159 1782) (Block.part data6_25 0 2907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 2159 1782 (by decide +kernel)) (Block.ok.part holds6_25 0 2907 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_23 1440 2501) (Block.part data6_24 0 2159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 1440 2501 (by decide +kernel)) (Block.ok.part holds6_24 0 2159 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_22 718 3223) (Block.part data6_23 0 1440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 718 3223 (by decide +kernel)) (Block.ok.part holds6_23 0 1440 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_21 160 3782) (Block.part data6_22 0 718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 160 3782 (by decide +kernel)) (Block.ok.part holds6_22 0 718 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_19 3323 618) (Block.add data6_20 (Block.part data6_21 0 160)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 3323 618 (by decide +kernel)) (Block.ok.add holds6_20 (Block.ok.part holds6_21 0 160 (by decide +kernel))))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_18 2549 1392) (Block.part data6_19 0 3323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 2549 1392 (by decide +kernel)) (Block.ok.part holds6_19 0 3323 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_17 1820 2121) (Block.part data6_18 0 2549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 1820 2121 (by decide +kernel)) (Block.ok.part holds6_18 0 2549 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_16 1100 2841) (Block.part data6_17 0 1820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 1100 2841 (by decide +kernel)) (Block.ok.part holds6_17 0 1820 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_15 448 3493) (Block.part data6_16 0 1100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 448 3493 (by decide +kernel)) (Block.ok.part holds6_16 0 1100 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_13 3739 202) (Block.add data6_14 (Block.part data6_15 0 448)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 3739 202 (by decide +kernel)) (Block.ok.add holds6_14 (Block.ok.part holds6_15 0 448 (by decide +kernel))))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_12 2929 1012) (Block.part data6_13 0 3739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2929 1012 (by decide +kernel)) (Block.ok.part holds6_13 0 3739 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_11 2186 1755) (Block.part data6_12 0 2929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 2186 1755 (by decide +kernel)) (Block.ok.part holds6_12 0 2929 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_10 1546 2396) (Block.part data6_11 0 2186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1546 2396 (by decide +kernel)) (Block.ok.part holds6_11 0 2186 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_9 917 3024) (Block.part data6_10 0 1546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 917 3024 (by decide +kernel)) (Block.ok.part holds6_10 0 1546 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 352 3589) (Block.part data6_9 0 917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 352 3589 (by decide +kernel)) (Block.ok.part holds6_9 0 917 (by decide +kernel)))
