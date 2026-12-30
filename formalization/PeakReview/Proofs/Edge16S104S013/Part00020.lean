module

public import PeakReview.Proofs.Edge16S104S013.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,362 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_16 2676 1275) (Block.part data8_17 0 2584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 2676 1275 (by decide +kernel)) (Block.ok.part holds8_17 0 2584 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_15 2791 1159) (Block.part data8_16 0 2676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 2791 1159 (by decide +kernel)) (Block.ok.part holds8_16 0 2676 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_14 2995 955) (Block.part data8_15 0 2791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2995 955 (by decide +kernel)) (Block.ok.part holds8_15 0 2791 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_13 3352 599) (Block.part data8_14 0 2995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 3352 599 (by decide +kernel)) (Block.ok.part holds8_14 0 2995 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_12 3734 216) (Block.part data8_13 0 3352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 3734 216 (by decide +kernel)) (Block.ok.part holds8_13 0 3352 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_11 3916 34) (Block.part data8_12 0 3734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 3916 34 (by decide +kernel)) (Block.ok.part holds8_12 0 3734 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.part data8_11 188 3728)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_11 188 3728 (by decide +kernel))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_10 438 3513) (Block.part data8_11 0 188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 438 3513 (by decide +kernel)) (Block.ok.part holds8_11 0 188 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_9 652 3298) (Block.part data8_10 0 438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 652 3298 (by decide +kernel)) (Block.ok.part holds8_10 0 438 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_8 912 3039) (Block.part data8_9 0 652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 912 3039 (by decide +kernel)) (Block.ok.part holds8_9 0 652 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_7 1219 2731) (Block.part data8_8 0 912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 1219 2731 (by decide +kernel)) (Block.ok.part holds8_8 0 912 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_6 1652 2298) (Block.part data8_7 0 1219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 1652 2298 (by decide +kernel)) (Block.ok.part holds8_7 0 1219 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 2021 1930) (Block.part data8_6 0 1652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2021 1930 (by decide +kernel)) (Block.ok.part holds8_6 0 1652 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 2389 1561) (Block.part data8_5 0 2021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2389 1561 (by decide +kernel)) (Block.ok.part holds8_5 0 2021 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 2630 1320) (Block.part data8_4 0 2389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2630 1320 (by decide +kernel)) (Block.ok.part holds8_4 0 2389 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 2878 1073) (Block.part data8_3 0 2630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2878 1073 (by decide +kernel)) (Block.ok.part holds8_3 0 2630 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 3239 711) (Block.part data8_2 0 2878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3239 711 (by decide +kernel)) (Block.ok.part holds8_2 0 2878 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3554 396) (Block.part data8_1 0 3239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3554 396 (by decide +kernel)) (Block.ok.part holds8_1 0 3239 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3554)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3554 (by decide +kernel))

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_30 3592 424) data7_31)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_30 3592 424 (by decide +kernel)) holds7_31)

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_29 3221 794) (Block.part data7_30 0 3592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_29 3221 794 (by decide +kernel)) (Block.ok.part holds7_30 0 3592 (by decide +kernel)))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_28 2689 1327) (Block.part data7_29 0 3221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_28 2689 1327 (by decide +kernel)) (Block.ok.part holds7_29 0 3221 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_27 2159 1857) (Block.part data7_28 0 2689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 2159 1857 (by decide +kernel)) (Block.ok.part holds7_28 0 2689 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_26 1520 2495) (Block.part data7_27 0 2159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 1520 2495 (by decide +kernel)) (Block.ok.part holds7_27 0 2159 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_25 837 3179) (Block.part data7_26 0 1520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 837 3179 (by decide +kernel)) (Block.ok.part holds7_26 0 1520 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_24 144 3871) (Block.part data7_25 0 837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 144 3871 (by decide +kernel)) (Block.ok.part holds7_25 0 837 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_22 3603 413) (Block.add data7_23 (Block.part data7_24 0 144)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 3603 413 (by decide +kernel)) (Block.ok.add holds7_23 (Block.ok.part holds7_24 0 144 (by decide +kernel))))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_21 3203 812) (Block.part data7_22 0 3603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 3203 812 (by decide +kernel)) (Block.ok.part holds7_22 0 3603 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_20 2908 1108) (Block.part data7_21 0 3203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 2908 1108 (by decide +kernel)) (Block.ok.part holds7_21 0 3203 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_19 2541 1475) (Block.part data7_20 0 2908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 2541 1475 (by decide +kernel)) (Block.ok.part holds7_20 0 2908 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_18 1992 2023) (Block.part data7_19 0 2541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 1992 2023 (by decide +kernel)) (Block.ok.part holds7_19 0 2541 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_17 1524 2492) (Block.part data7_18 0 1992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 1524 2492 (by decide +kernel)) (Block.ok.part holds7_18 0 1992 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_16 1053 2962) (Block.part data7_17 0 1524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 1053 2962 (by decide +kernel)) (Block.ok.part holds7_17 0 1524 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_15 566 3450) (Block.part data7_16 0 1053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 566 3450 (by decide +kernel)) (Block.ok.part holds7_16 0 1053 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_14 427 3589) (Block.part data7_15 0 566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 427 3589 (by decide +kernel)) (Block.ok.part holds7_15 0 566 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_13 22 3993) (Block.part data7_14 0 427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 22 3993 (by decide +kernel)) (Block.ok.part holds7_14 0 427 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_11 3587 429) (Block.add data7_12 (Block.part data7_13 0 22)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 3587 429 (by decide +kernel)) (Block.ok.add holds7_12 (Block.ok.part holds7_13 0 22 (by decide +kernel))))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_10 3094 921) (Block.part data7_11 0 3587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 3094 921 (by decide +kernel)) (Block.ok.part holds7_11 0 3587 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_9 2592 1424) (Block.part data7_10 0 3094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 2592 1424 (by decide +kernel)) (Block.ok.part holds7_10 0 3094 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_8 2299 1716) (Block.part data7_9 0 2592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2299 1716 (by decide +kernel)) (Block.ok.part holds7_9 0 2592 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 1903 2113) (Block.part data7_8 0 2299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1903 2113 (by decide +kernel)) (Block.ok.part holds7_8 0 2299 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_6 1573 2443) (Block.part data7_7 0 1903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 1573 2443 (by decide +kernel)) (Block.ok.part holds7_7 0 1903 (by decide +kernel)))
