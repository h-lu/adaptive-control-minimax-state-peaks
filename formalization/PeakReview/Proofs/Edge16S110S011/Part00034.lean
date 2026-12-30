module

public import PeakReview.Proofs.Edge16S110S011.Part00027

/-! Terminal root 16. The kernel checks every transition on 164,812 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_23 2366 1608) (Block.part data7_24 0 2950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 2366 1608 (by decide +kernel)) (Block.ok.part holds7_24 0 2950 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_22 1716 2257) (Block.part data7_23 0 2366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 1716 2257 (by decide +kernel)) (Block.ok.part holds7_23 0 2366 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_21 1217 2756) (Block.part data7_22 0 1716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 1217 2756 (by decide +kernel)) (Block.ok.part holds7_22 0 1716 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_20 644 3329) (Block.part data7_21 0 1217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 644 3329 (by decide +kernel)) (Block.ok.part holds7_21 0 1217 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_19 79 3894) (Block.part data7_20 0 644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 79 3894 (by decide +kernel)) (Block.ok.part holds7_20 0 644 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_17 3573 401) (Block.add data7_18 (Block.part data7_19 0 79)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 3573 401 (by decide +kernel)) (Block.ok.add holds7_18 (Block.ok.part holds7_19 0 79 (by decide +kernel))))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_16 3166 807) (Block.part data7_17 0 3573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 3166 807 (by decide +kernel)) (Block.ok.part holds7_17 0 3573 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_15 2648 1325) (Block.part data7_16 0 3166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 2648 1325 (by decide +kernel)) (Block.ok.part holds7_16 0 3166 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_14 2090 1883) (Block.part data7_15 0 2648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 2090 1883 (by decide +kernel)) (Block.ok.part holds7_15 0 2648 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_13 1548 2425) (Block.part data7_14 0 2090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 1548 2425 (by decide +kernel)) (Block.ok.part holds7_14 0 2090 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_12 1126 2847) (Block.part data7_13 0 1548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1126 2847 (by decide +kernel)) (Block.ok.part holds7_13 0 1548 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_11 535 3439) (Block.part data7_12 0 1126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 535 3439 (by decide +kernel)) (Block.ok.part holds7_12 0 1126 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_10 148 3825) (Block.part data7_11 0 535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 148 3825 (by decide +kernel)) (Block.ok.part holds7_11 0 535 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_8 3700 273) (Block.add data7_9 (Block.part data7_10 0 148)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 3700 273 (by decide +kernel)) (Block.ok.add holds7_9 (Block.ok.part holds7_10 0 148 (by decide +kernel))))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 3219 754) (Block.part data7_8 0 3700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3219 754 (by decide +kernel)) (Block.ok.part holds7_8 0 3700 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_6 2644 1329) (Block.part data7_7 0 3219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2644 1329 (by decide +kernel)) (Block.ok.part holds7_7 0 3219 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 2301 1673) (Block.part data7_6 0 2644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2301 1673 (by decide +kernel)) (Block.ok.part holds7_6 0 2644 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 1871 2102) (Block.part data7_5 0 2301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1871 2102 (by decide +kernel)) (Block.ok.part holds7_5 0 2301 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 1448 2525) (Block.part data7_4 0 1871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1448 2525 (by decide +kernel)) (Block.ok.part holds7_4 0 1871 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 1005 2968) (Block.part data7_3 0 1448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1005 2968 (by decide +kernel)) (Block.ok.part holds7_3 0 1448 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 476 3497) (Block.part data7_2 0 1005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 476 3497 (by decide +kernel)) (Block.ok.part holds7_2 0 1005 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 476 (by decide +kernel)))

theorem holds5_28 : Block.ok 16 data5_28 :=
  Block.pass (b := (Block.add (Block.part data6_35 2584 1347) data6_36)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_35 2584 1347 (by decide +kernel)) holds6_36)

theorem holds5_27 : Block.ok 16 data5_27 :=
  Block.pass (b := (Block.add (Block.part data6_34 1302 2629) (Block.part data6_35 0 2584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_34 1302 2629 (by decide +kernel)) (Block.ok.part holds6_35 0 2584 (by decide +kernel)))

theorem holds5_26 : Block.ok 16 data5_26 :=
  Block.pass (b := (Block.add (Block.part data6_33 12 3919) (Block.part data6_34 0 1302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_33 12 3919 (by decide +kernel)) (Block.ok.part holds6_34 0 1302 (by decide +kernel)))

theorem holds5_25 : Block.ok 16 data5_25 :=
  Block.pass (b := (Block.add (Block.part data6_31 2722 1209) (Block.add data6_32 (Block.part data6_33 0 12)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_31 2722 1209 (by decide +kernel)) (Block.ok.add holds6_32 (Block.ok.part holds6_33 0 12 (by decide +kernel))))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_30 1497 2433) (Block.part data6_31 0 2722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_30 1497 2433 (by decide +kernel)) (Block.ok.part holds6_31 0 2722 (by decide +kernel)))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_29 331 3600) (Block.part data6_30 0 1497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_29 331 3600 (by decide +kernel)) (Block.ok.part holds6_30 0 1497 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_27 3266 665) (Block.add data6_28 (Block.part data6_29 0 331)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 3266 665 (by decide +kernel)) (Block.ok.add holds6_28 (Block.ok.part holds6_29 0 331 (by decide +kernel))))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_26 2121 1810) (Block.part data6_27 0 3266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_26 2121 1810 (by decide +kernel)) (Block.ok.part holds6_27 0 3266 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_25 1091 2840) (Block.part data6_26 0 2121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 1091 2840 (by decide +kernel)) (Block.ok.part holds6_26 0 2121 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_24 59 3871) (Block.part data6_25 0 1091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 59 3871 (by decide +kernel)) (Block.ok.part holds6_25 0 1091 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_22 3006 925) (Block.add data6_23 (Block.part data6_24 0 59)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 3006 925 (by decide +kernel)) (Block.ok.add holds6_23 (Block.ok.part holds6_24 0 59 (by decide +kernel))))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_21 1938 1993) (Block.part data6_22 0 3006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 1938 1993 (by decide +kernel)) (Block.ok.part holds6_22 0 3006 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_20 909 3022) (Block.part data6_21 0 1938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 909 3022 (by decide +kernel)) (Block.ok.part holds6_21 0 1938 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_18 3836 94) (Block.add data6_19 (Block.part data6_20 0 909)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 3836 94 (by decide +kernel)) (Block.ok.add holds6_19 (Block.ok.part holds6_20 0 909 (by decide +kernel))))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_17 2734 1197) (Block.part data6_18 0 3836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 2734 1197 (by decide +kernel)) (Block.ok.part holds6_18 0 3836 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_16 1436 2495) (Block.part data6_17 0 2734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 1436 2495 (by decide +kernel)) (Block.ok.part holds6_17 0 2734 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_15 373 3558) (Block.part data6_16 0 1436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 373 3558 (by decide +kernel)) (Block.ok.part holds6_16 0 1436 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_13 3214 717) (Block.add data6_14 (Block.part data6_15 0 373)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 3214 717 (by decide +kernel)) (Block.ok.add holds6_14 (Block.ok.part holds6_15 0 373 (by decide +kernel))))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_12 2121 1809) (Block.part data6_13 0 3214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2121 1809 (by decide +kernel)) (Block.ok.part holds6_13 0 3214 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_11 1092 2839) (Block.part data6_12 0 2121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 1092 2839 (by decide +kernel)) (Block.ok.part holds6_12 0 2121 (by decide +kernel)))
