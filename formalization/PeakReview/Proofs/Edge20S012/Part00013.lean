module

public import PeakReview.Proofs.Edge20S012.Part00006

/-! Terminal root 20. The kernel checks every transition on 163,977 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_17 : Block.ok 20 data20_17 :=
  Block.pass (b := (Block.part data21_10 706 2242)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_10 706 2242 (by decide +kernel))

theorem holds20_16 : Block.ok 20 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_9 2599 1415) (Block.part data21_10 0 706))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2599 1415 (by decide +kernel)) (Block.ok.part holds21_10 0 706 (by decide +kernel)))

theorem holds20_15 : Block.ok 20 data20_15 :=
  Block.pass (b := (Block.part data21_9 523 2076)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 523 2076 (by decide +kernel))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_8 2540 1474) (Block.part data21_9 0 523))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2540 1474 (by decide +kernel)) (Block.ok.part holds21_9 0 523 (by decide +kernel)))

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.part data21_8 425 2115)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 425 2115 (by decide +kernel))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_7 2256 1758) (Block.part data21_8 0 425))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2256 1758 (by decide +kernel)) (Block.ok.part holds21_8 0 425 (by decide +kernel)))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_6 3861 153) (Block.part data21_7 0 2256))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3861 153 (by decide +kernel)) (Block.ok.part holds21_7 0 2256 (by decide +kernel)))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.part data21_6 1526 2335)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 1526 2335 (by decide +kernel))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_5 2916 1098) (Block.part data21_6 0 1526))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2916 1098 (by decide +kernel)) (Block.ok.part holds21_6 0 1526 (by decide +kernel)))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.part data21_5 280 2636)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 280 2636 (by decide +kernel))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_4 1495 2519) (Block.part data21_5 0 280))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1495 2519 (by decide +kernel)) (Block.ok.part holds21_5 0 280 (by decide +kernel)))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_3 2608 1406) (Block.part data21_4 0 1495))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2608 1406 (by decide +kernel)) (Block.ok.part holds21_4 0 1495 (by decide +kernel)))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_2 3904 110) (Block.part data21_3 0 2608))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3904 110 (by decide +kernel)) (Block.ok.part holds21_3 0 2608 (by decide +kernel)))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.part data21_2 1517 2387)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 1517 2387 (by decide +kernel))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 3278 736) (Block.part data21_2 0 1517))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3278 736 (by decide +kernel)) (Block.ok.part holds21_2 0 1517 (by decide +kernel)))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.part data21_1 916 2362)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 916 2362 (by decide +kernel))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2481 1532) (Block.part data21_1 0 916))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2481 1532 (by decide +kernel)) (Block.ok.part holds21_1 0 916 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2481)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2481 (by decide +kernel))

theorem holds19_31 : Block.ok 20 data19_31 :=
  Block.pass (b := (Block.part data20_21 1513 2344)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_21 1513 2344 (by decide +kernel))

theorem holds19_30 : Block.ok 20 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_20 2599 1257) (Block.part data20_21 0 1513))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 2599 1257 (by decide +kernel)) (Block.ok.part holds20_21 0 1513 (by decide +kernel)))

theorem holds19_29 : Block.ok 20 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_19 3646 210) (Block.part data20_20 0 2599))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 3646 210 (by decide +kernel)) (Block.ok.part holds20_20 0 2599 (by decide +kernel)))

theorem holds19_28 : Block.ok 20 data19_28 :=
  Block.pass (b := (Block.part data20_19 1057 2589)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_19 1057 2589 (by decide +kernel))

theorem holds19_27 : Block.ok 20 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_18 2252 1604) (Block.part data20_19 0 1057))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 2252 1604 (by decide +kernel)) (Block.ok.part holds20_19 0 1057 (by decide +kernel)))

theorem holds19_26 : Block.ok 20 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_17 3431 425) (Block.part data20_18 0 2252))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 3431 425 (by decide +kernel)) (Block.ok.part holds20_18 0 2252 (by decide +kernel)))

theorem holds19_25 : Block.ok 20 data19_25 :=
  Block.pass (b := (Block.part data20_17 880 2551)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_17 880 2551 (by decide +kernel))

theorem holds19_24 : Block.ok 20 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_16 2005 1851) (Block.part data20_17 0 880))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2005 1851 (by decide +kernel)) (Block.ok.part holds20_17 0 880 (by decide +kernel)))

theorem holds19_23 : Block.ok 20 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_15 3091 765) (Block.part data20_16 0 2005))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3091 765 (by decide +kernel)) (Block.ok.part holds20_16 0 2005 (by decide +kernel)))

theorem holds19_22 : Block.ok 20 data19_22 :=
  Block.pass (b := (Block.part data20_15 418 2673)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_15 418 2673 (by decide +kernel))

theorem holds19_21 : Block.ok 20 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_14 1535 2321) (Block.part data20_15 0 418))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1535 2321 (by decide +kernel)) (Block.ok.part holds20_15 0 418 (by decide +kernel)))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_13 2580 1276) (Block.part data20_14 0 1535))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2580 1276 (by decide +kernel)) (Block.ok.part holds20_14 0 1535 (by decide +kernel)))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_12 3670 186) (Block.part data20_13 0 2580))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 3670 186 (by decide +kernel)) (Block.ok.part holds20_13 0 2580 (by decide +kernel)))

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.part data20_12 995 2675)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_12 995 2675 (by decide +kernel))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_11 2374 1482) (Block.part data20_12 0 995))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2374 1482 (by decide +kernel)) (Block.ok.part holds20_12 0 995 (by decide +kernel)))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.part data20_11 83 2291)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_11 83 2291 (by decide +kernel))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_10 1573 2283) (Block.part data20_11 0 83))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 1573 2283 (by decide +kernel)) (Block.ok.part holds20_11 0 83 (by decide +kernel)))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_9 2954 902) (Block.part data20_10 0 1573))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 2954 902 (by decide +kernel)) (Block.ok.part holds20_10 0 1573 (by decide +kernel)))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.part data20_9 55 2899)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_9 55 2899 (by decide +kernel))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_8 944 2912) (Block.part data20_9 0 55))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 944 2912 (by decide +kernel)) (Block.ok.part holds20_9 0 55 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_7 1807 2049) (Block.part data20_8 0 944))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1807 2049 (by decide +kernel)) (Block.ok.part holds20_8 0 944 (by decide +kernel)))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_6 2480 1376) (Block.part data20_7 0 1807))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2480 1376 (by decide +kernel)) (Block.ok.part holds20_7 0 1807 (by decide +kernel)))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_5 3352 504) (Block.part data20_6 0 2480))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3352 504 (by decide +kernel)) (Block.ok.part holds20_6 0 2480 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.part data20_5 623 2729)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_5 623 2729 (by decide +kernel))
