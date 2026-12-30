module

public import PeakReview.Proofs.Edge16S102.Part00069

/-! Terminal root 16. The kernel checks every transition on 167,349 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1437 2593) (Block.part data19_3 0 2186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1437 2593 (by decide +kernel)) (Block.ok.part holds19_3 0 2186 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 751 3279) (Block.part data19_2 0 1437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 751 3279 (by decide +kernel)) (Block.ok.part holds19_2 0 1437 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 751 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_36 3344 672) data18_37)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 3344 672 (by decide +kernel)) holds18_37)

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_35 2434 1581) (Block.part data18_36 0 3344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 2434 1581 (by decide +kernel)) (Block.ok.part holds18_36 0 3344 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_34 1442 2574) (Block.part data18_35 0 2434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 1442 2574 (by decide +kernel)) (Block.ok.part holds18_35 0 2434 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_33 348 3668) (Block.part data18_34 0 1442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 348 3668 (by decide +kernel)) (Block.ok.part holds18_34 0 1442 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_31 3441 575) (Block.add data18_32 (Block.part data18_33 0 348)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 3441 575 (by decide +kernel)) (Block.ok.add holds18_32 (Block.ok.part holds18_33 0 348 (by decide +kernel))))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_30 2348 1668) (Block.part data18_31 0 3441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 2348 1668 (by decide +kernel)) (Block.ok.part holds18_31 0 3441 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_29 1244 2771) (Block.part data18_30 0 2348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 1244 2771 (by decide +kernel)) (Block.ok.part holds18_30 0 2348 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_28 140 3876) (Block.part data18_29 0 1244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 140 3876 (by decide +kernel)) (Block.ok.part holds18_29 0 1244 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_26 2970 1045) (Block.add data18_27 (Block.part data18_28 0 140)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2970 1045 (by decide +kernel)) (Block.ok.add holds18_27 (Block.ok.part holds18_28 0 140 (by decide +kernel))))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_25 1877 2139) (Block.part data18_26 0 2970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 1877 2139 (by decide +kernel)) (Block.ok.part holds18_26 0 2970 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_24 689 3327) (Block.part data18_25 0 1877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 689 3327 (by decide +kernel)) (Block.ok.part holds18_25 0 1877 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_22 3424 592) (Block.add data18_23 (Block.part data18_24 0 689)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 3424 592 (by decide +kernel)) (Block.ok.add holds18_23 (Block.ok.part holds18_24 0 689 (by decide +kernel))))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_21 2276 1740) (Block.part data18_22 0 3424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2276 1740 (by decide +kernel)) (Block.ok.part holds18_22 0 3424 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_20 930 3085) (Block.part data18_21 0 2276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 930 3085 (by decide +kernel)) (Block.ok.part holds18_21 0 2276 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 3827 189) (Block.add data18_19 (Block.part data18_20 0 930)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3827 189 (by decide +kernel)) (Block.ok.add holds18_19 (Block.ok.part holds18_20 0 930 (by decide +kernel))))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 2701 1314) (Block.part data18_18 0 3827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2701 1314 (by decide +kernel)) (Block.ok.part holds18_18 0 3827 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 1540 2476) (Block.part data18_17 0 2701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1540 2476 (by decide +kernel)) (Block.ok.part holds18_17 0 2701 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_15 580 3436) (Block.part data18_16 0 1540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 580 3436 (by decide +kernel)) (Block.ok.part holds18_16 0 1540 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 3570 446) (Block.add data18_14 (Block.part data18_15 0 580)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3570 446 (by decide +kernel)) (Block.ok.add holds18_14 (Block.ok.part holds18_15 0 580 (by decide +kernel))))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 2512 1504) (Block.part data18_13 0 3570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2512 1504 (by decide +kernel)) (Block.ok.part holds18_13 0 3570 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 1503 2512) (Block.part data18_12 0 2512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1503 2512 (by decide +kernel)) (Block.ok.part holds18_12 0 2512 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_10 408 3608) (Block.part data18_11 0 1503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 408 3608 (by decide +kernel)) (Block.ok.part holds18_11 0 1503 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 3340 675) (Block.add data18_9 (Block.part data18_10 0 408)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3340 675 (by decide +kernel)) (Block.ok.add holds18_9 (Block.ok.part holds18_10 0 408 (by decide +kernel))))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 2381 1635) (Block.part data18_8 0 3340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2381 1635 (by decide +kernel)) (Block.ok.part holds18_8 0 3340 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 1393 2623) (Block.part data18_7 0 2381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1393 2623 (by decide +kernel)) (Block.ok.part holds18_7 0 2381 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 285 3730) (Block.part data18_6 0 1393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 285 3730 (by decide +kernel)) (Block.ok.part holds18_6 0 1393 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3284 732) (Block.add data18_4 (Block.part data18_5 0 285)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3284 732 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 285 (by decide +kernel))))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2186 1829) (Block.part data18_3 0 3284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2186 1829 (by decide +kernel)) (Block.ok.part holds18_3 0 3284 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1052 2964) (Block.part data18_2 0 2186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1052 2964 (by decide +kernel)) (Block.ok.part holds18_2 0 2186 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1052))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1052 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_28 3014 984) data17_29)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 3014 984 (by decide +kernel)) holds17_29)

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_27 1988 2009) (Block.part data17_28 0 3014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 1988 2009 (by decide +kernel)) (Block.ok.part holds17_28 0 3014 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_26 867 3131) (Block.part data17_27 0 1988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 867 3131 (by decide +kernel)) (Block.ok.part holds17_27 0 1988 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_24 3962 36) (Block.add data17_25 (Block.part data17_26 0 867)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 3962 36 (by decide +kernel)) (Block.ok.add holds17_25 (Block.ok.part holds17_26 0 867 (by decide +kernel))))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 2909 1088) (Block.part data17_24 0 3962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 2909 1088 (by decide +kernel)) (Block.ok.part holds17_24 0 3962 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_22 1835 2163) (Block.part data17_23 0 2909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 1835 2163 (by decide +kernel)) (Block.ok.part holds17_23 0 2909 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_21 632 3366) (Block.part data17_22 0 1835))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 632 3366 (by decide +kernel)) (Block.ok.part holds17_22 0 1835 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 3371 627) (Block.add data17_20 (Block.part data17_21 0 632)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 3371 627 (by decide +kernel)) (Block.ok.add holds17_20 (Block.ok.part holds17_21 0 632 (by decide +kernel))))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 2004 1993) (Block.part data17_19 0 3371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 2004 1993 (by decide +kernel)) (Block.ok.part holds17_19 0 3371 (by decide +kernel)))
