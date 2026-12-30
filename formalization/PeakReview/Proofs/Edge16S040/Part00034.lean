module

public import PeakReview.Proofs.Edge16S040.Part00027

/-! Terminal root 16. The kernel checks every transition on 165,824 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S040
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.part data22_10 309 3241)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_10 309 3241 (by decide +kernel))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_9 941 3008) (Block.part data22_10 0 309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 941 3008 (by decide +kernel)) (Block.ok.part holds22_10 0 309 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_8 1446 2502) (Block.part data22_9 0 941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1446 2502 (by decide +kernel)) (Block.ok.part holds22_9 0 941 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_7 2078 1870) (Block.part data22_8 0 1446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2078 1870 (by decide +kernel)) (Block.ok.part holds22_8 0 1446 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_6 2745 1203) (Block.part data22_7 0 2078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2745 1203 (by decide +kernel)) (Block.ok.part holds22_7 0 2078 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_5 3419 529) (Block.part data22_6 0 2745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3419 529 (by decide +kernel)) (Block.ok.part holds22_6 0 2745 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.part data22_5 219 3200)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 219 3200 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 779 3169) (Block.part data22_5 0 219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 779 3169 (by decide +kernel)) (Block.ok.part holds22_5 0 219 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 1444 2504) (Block.part data22_4 0 779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1444 2504 (by decide +kernel)) (Block.ok.part holds22_4 0 779 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2175 1773) (Block.part data22_3 0 1444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2175 1773 (by decide +kernel)) (Block.ok.part holds22_3 0 1444 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2792 1156) (Block.part data22_2 0 2175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2792 1156 (by decide +kernel)) (Block.ok.part holds22_2 0 2175 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3413 535) (Block.part data22_1 0 2792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3413 535 (by decide +kernel)) (Block.ok.part holds22_1 0 2792 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3413)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3413 (by decide +kernel))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.part data21_35 937 3010)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_35 937 3010 (by decide +kernel))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_34 1530 2417) (Block.part data21_35 0 937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 1530 2417 (by decide +kernel)) (Block.ok.part holds21_35 0 937 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_33 2058 1889) (Block.part data21_34 0 1530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 2058 1889 (by decide +kernel)) (Block.ok.part holds21_34 0 1530 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_32 2546 1401) (Block.part data21_33 0 2058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 2546 1401 (by decide +kernel)) (Block.ok.part holds21_33 0 2058 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_31 3058 889) (Block.part data21_32 0 2546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 3058 889 (by decide +kernel)) (Block.ok.part holds21_32 0 2546 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_30 3584 362) (Block.part data21_31 0 3058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 3584 362 (by decide +kernel)) (Block.ok.part holds21_31 0 3058 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.part data21_30 144 3440)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_30 144 3440 (by decide +kernel))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_29 702 3245) (Block.part data21_30 0 144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 702 3245 (by decide +kernel)) (Block.ok.part holds21_30 0 144 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_28 1127 2820) (Block.part data21_29 0 702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 1127 2820 (by decide +kernel)) (Block.ok.part holds21_29 0 702 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_27 1506 2441) (Block.part data21_28 0 1127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 1506 2441 (by decide +kernel)) (Block.ok.part holds21_28 0 1127 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_26 1834 2113) (Block.part data21_27 0 1506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 1834 2113 (by decide +kernel)) (Block.ok.part holds21_27 0 1506 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_25 2209 1737) (Block.part data21_26 0 1834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 2209 1737 (by decide +kernel)) (Block.ok.part holds21_26 0 1834 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_24 2485 1462) (Block.part data21_25 0 2209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 2485 1462 (by decide +kernel)) (Block.ok.part holds21_25 0 2209 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_23 2759 1188) (Block.part data21_24 0 2485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 2759 1188 (by decide +kernel)) (Block.ok.part holds21_24 0 2485 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_22 3131 816) (Block.part data21_23 0 2759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 3131 816 (by decide +kernel)) (Block.ok.part holds21_23 0 2759 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_21 3335 612) (Block.part data21_22 0 3131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 3335 612 (by decide +kernel)) (Block.ok.part holds21_22 0 3131 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_20 3670 276) (Block.part data21_21 0 3335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 3670 276 (by decide +kernel)) (Block.ok.part holds21_21 0 3335 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.part data21_20 150 3520)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_20 150 3520 (by decide +kernel))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_19 564 3383) (Block.part data21_20 0 150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 564 3383 (by decide +kernel)) (Block.ok.part holds21_20 0 150 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_18 961 2986) (Block.part data21_19 0 564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 961 2986 (by decide +kernel)) (Block.ok.part holds21_19 0 564 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_17 1547 2400) (Block.part data21_18 0 961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 1547 2400 (by decide +kernel)) (Block.ok.part holds21_18 0 961 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_16 2014 1933) (Block.part data21_17 0 1547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 2014 1933 (by decide +kernel)) (Block.ok.part holds21_17 0 1547 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_15 2478 1468) (Block.part data21_16 0 2014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 2478 1468 (by decide +kernel)) (Block.ok.part holds21_16 0 2014 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_14 2849 1098) (Block.part data21_15 0 2478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 2849 1098 (by decide +kernel)) (Block.ok.part holds21_15 0 2478 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_13 3463 484) (Block.part data21_14 0 2849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 3463 484 (by decide +kernel)) (Block.ok.part holds21_14 0 2849 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.part data21_13 168 3295)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_13 168 3295 (by decide +kernel))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_12 815 3132) (Block.part data21_13 0 168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 815 3132 (by decide +kernel)) (Block.ok.part holds21_13 0 168 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_11 1497 2450) (Block.part data21_12 0 815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1497 2450 (by decide +kernel)) (Block.ok.part holds21_12 0 815 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_10 2035 1911) (Block.part data21_11 0 1497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2035 1911 (by decide +kernel)) (Block.ok.part holds21_11 0 1497 (by decide +kernel)))
