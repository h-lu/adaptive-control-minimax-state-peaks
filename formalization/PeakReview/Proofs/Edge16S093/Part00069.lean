module

public import PeakReview.Proofs.Edge16S093.Part00062

/-! Terminal root 16. The kernel checks every transition on 167,533 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S093
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 4009 6) (Block.add data19_5 (Block.part data19_6 0 13)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 4009 6 (by decide +kernel)) (Block.ok.add holds19_5 (Block.ok.part holds19_6 0 13 (by decide +kernel))))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 3980 34) (Block.part data19_4 0 4009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3980 34 (by decide +kernel)) (Block.ok.part holds19_4 0 4009 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 3969 46) (Block.part data19_3 0 3980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3969 46 (by decide +kernel)) (Block.ok.part holds19_3 0 3980 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 3925 89) (Block.part data19_2 0 3969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3925 89 (by decide +kernel)) (Block.ok.part holds19_2 0 3969 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3972 42) (Block.part data19_1 0 3925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3972 42 (by decide +kernel)) (Block.ok.part holds19_1 0 3925 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3972)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3972 (by decide +kernel))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_36 3634 326) data18_37)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 3634 326 (by decide +kernel)) holds18_37)

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_35 2954 1006) (Block.part data18_36 0 3634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 2954 1006 (by decide +kernel)) (Block.ok.part holds18_36 0 3634 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_34 2203 1757) (Block.part data18_35 0 2954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 2203 1757 (by decide +kernel)) (Block.ok.part holds18_35 0 2954 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_33 1368 2592) (Block.part data18_34 0 2203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 1368 2592 (by decide +kernel)) (Block.ok.part holds18_34 0 2203 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_32 438 3522) (Block.part data18_33 0 1368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 438 3522 (by decide +kernel)) (Block.ok.part holds18_33 0 1368 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_30 3407 553) (Block.add data18_31 (Block.part data18_32 0 438)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 3407 553 (by decide +kernel)) (Block.ok.add holds18_31 (Block.ok.part holds18_32 0 438 (by decide +kernel))))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_29 2383 1577) (Block.part data18_30 0 3407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 2383 1577 (by decide +kernel)) (Block.ok.part holds18_30 0 3407 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_28 1457 2503) (Block.part data18_29 0 2383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 1457 2503 (by decide +kernel)) (Block.ok.part holds18_29 0 2383 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_27 418 3542) (Block.part data18_28 0 1457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 418 3542 (by decide +kernel)) (Block.ok.part holds18_28 0 1457 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_25 3350 611) (Block.add data18_26 (Block.part data18_27 0 418)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 3350 611 (by decide +kernel)) (Block.ok.add holds18_26 (Block.ok.part holds18_27 0 418 (by decide +kernel))))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_24 2371 1589) (Block.part data18_25 0 3350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 2371 1589 (by decide +kernel)) (Block.ok.part holds18_25 0 3350 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_23 1492 2468) (Block.part data18_24 0 2371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 1492 2468 (by decide +kernel)) (Block.ok.part holds18_24 0 2371 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_22 556 3404) (Block.part data18_23 0 1492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 556 3404 (by decide +kernel)) (Block.ok.part holds18_23 0 1492 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_20 3565 395) (Block.add data18_21 (Block.part data18_22 0 556)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 3565 395 (by decide +kernel)) (Block.ok.add holds18_21 (Block.ok.part holds18_22 0 556 (by decide +kernel))))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_19 2641 1319) (Block.part data18_20 0 3565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 2641 1319 (by decide +kernel)) (Block.ok.part holds18_20 0 3565 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 1698 2263) (Block.part data18_19 0 2641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 1698 2263 (by decide +kernel)) (Block.ok.part holds18_19 0 2641 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 815 3145) (Block.part data18_18 0 1698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 815 3145 (by decide +kernel)) (Block.ok.part holds18_18 0 1698 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_15 3745 215) (Block.add data18_16 (Block.part data18_17 0 815)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3745 215 (by decide +kernel)) (Block.ok.add holds18_16 (Block.ok.part holds18_17 0 815 (by decide +kernel))))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_14 2678 1282) (Block.part data18_15 0 3745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 2678 1282 (by decide +kernel)) (Block.ok.part holds18_15 0 3745 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 1607 2353) (Block.part data18_14 0 2678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 1607 2353 (by decide +kernel)) (Block.ok.part holds18_14 0 2678 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 682 3279) (Block.part data18_13 0 1607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 682 3279 (by decide +kernel)) (Block.ok.part holds18_13 0 1607 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_10 3837 123) (Block.add data18_11 (Block.part data18_12 0 682)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 3837 123 (by decide +kernel)) (Block.ok.add holds18_11 (Block.ok.part holds18_12 0 682 (by decide +kernel))))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 2943 1017) (Block.part data18_10 0 3837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 2943 1017 (by decide +kernel)) (Block.ok.part holds18_10 0 3837 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 2024 1936) (Block.part data18_9 0 2943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2024 1936 (by decide +kernel)) (Block.ok.part holds18_9 0 2943 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 1083 2877) (Block.part data18_8 0 2024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1083 2877 (by decide +kernel)) (Block.ok.part holds18_8 0 2024 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 98 3863) (Block.part data18_7 0 1083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 98 3863 (by decide +kernel)) (Block.ok.part holds18_7 0 1083 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 3356 604) (Block.add data18_5 (Block.part data18_6 0 98)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3356 604 (by decide +kernel)) (Block.ok.add holds18_5 (Block.ok.part holds18_6 0 98 (by decide +kernel))))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 2613 1347) (Block.part data18_4 0 3356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2613 1347 (by decide +kernel)) (Block.ok.part holds18_4 0 3356 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1758 2202) (Block.part data18_3 0 2613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1758 2202 (by decide +kernel)) (Block.ok.part holds18_3 0 2613 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 864 3096) (Block.part data18_2 0 1758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 864 3096 (by decide +kernel)) (Block.ok.part holds18_2 0 1758 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 864 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_29 3441 551) data17_30)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 3441 551 (by decide +kernel)) holds17_30)

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_28 2707 1286) (Block.part data17_29 0 3441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 2707 1286 (by decide +kernel)) (Block.ok.part holds17_29 0 3441 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_27 1668 2324) (Block.part data17_28 0 2707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 1668 2324 (by decide +kernel)) (Block.ok.part holds17_28 0 2707 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_26 619 3373) (Block.part data17_27 0 1668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 619 3373 (by decide +kernel)) (Block.ok.part holds17_27 0 1668 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_24 3343 649) (Block.add data17_25 (Block.part data17_26 0 619)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 3343 649 (by decide +kernel)) (Block.ok.add holds17_25 (Block.ok.part holds17_26 0 619 (by decide +kernel))))
