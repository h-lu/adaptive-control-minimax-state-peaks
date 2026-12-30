module

public import PeakReview.Proofs.Edge20S015.Part00054

/-! Terminal root 20. The kernel checks every transition on 166,961 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S015
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_38 : Block.ok 20 data14_38 :=
  Block.pass (b := (Block.add (Block.part data15_46 3571 427) data15_47)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_46 3571 427 (by decide +kernel)) holds15_47)

theorem holds14_37 : Block.ok 20 data14_37 :=
  Block.pass (b := (Block.add (Block.part data15_45 2913 1085) (Block.part data15_46 0 3571))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_45 2913 1085 (by decide +kernel)) (Block.ok.part holds15_46 0 3571 (by decide +kernel)))

theorem holds14_36 : Block.ok 20 data14_36 :=
  Block.pass (b := (Block.add (Block.part data15_44 2210 1788) (Block.part data15_45 0 2913))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_44 2210 1788 (by decide +kernel)) (Block.ok.part holds15_45 0 2913 (by decide +kernel)))

theorem holds14_35 : Block.ok 20 data14_35 :=
  Block.pass (b := (Block.add (Block.part data15_43 1355 2643) (Block.part data15_44 0 2210))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_43 1355 2643 (by decide +kernel)) (Block.ok.part holds15_44 0 2210 (by decide +kernel)))

theorem holds14_34 : Block.ok 20 data14_34 :=
  Block.pass (b := (Block.add (Block.part data15_42 531 3467) (Block.part data15_43 0 1355))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_42 531 3467 (by decide +kernel)) (Block.ok.part holds15_43 0 1355 (by decide +kernel)))

theorem holds14_33 : Block.ok 20 data14_33 :=
  Block.pass (b := (Block.add (Block.part data15_40 3506 492) (Block.add data15_41 (Block.part data15_42 0 531)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_40 3506 492 (by decide +kernel)) (Block.ok.add holds15_41 (Block.ok.part holds15_42 0 531 (by decide +kernel))))

theorem holds14_32 : Block.ok 20 data14_32 :=
  Block.pass (b := (Block.add (Block.part data15_39 2408 1590) (Block.part data15_40 0 3506))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_39 2408 1590 (by decide +kernel)) (Block.ok.part holds15_40 0 3506 (by decide +kernel)))

theorem holds14_31 : Block.ok 20 data14_31 :=
  Block.pass (b := (Block.add (Block.part data15_38 1344 2654) (Block.part data15_39 0 2408))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_38 1344 2654 (by decide +kernel)) (Block.ok.part holds15_39 0 2408 (by decide +kernel)))

theorem holds14_30 : Block.ok 20 data14_30 :=
  Block.pass (b := (Block.add (Block.part data15_37 374 3624) (Block.part data15_38 0 1344))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_37 374 3624 (by decide +kernel)) (Block.ok.part holds15_38 0 1344 (by decide +kernel)))

theorem holds14_29 : Block.ok 20 data14_29 :=
  Block.pass (b := (Block.add (Block.part data15_35 3381 617) (Block.add data15_36 (Block.part data15_37 0 374)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_35 3381 617 (by decide +kernel)) (Block.ok.add holds15_36 (Block.ok.part holds15_37 0 374 (by decide +kernel))))

theorem holds14_28 : Block.ok 20 data14_28 :=
  Block.pass (b := (Block.add (Block.part data15_34 2437 1561) (Block.part data15_35 0 3381))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_34 2437 1561 (by decide +kernel)) (Block.ok.part holds15_35 0 3381 (by decide +kernel)))

theorem holds14_27 : Block.ok 20 data14_27 :=
  Block.pass (b := (Block.add (Block.part data15_33 1396 2602) (Block.part data15_34 0 2437))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_33 1396 2602 (by decide +kernel)) (Block.ok.part holds15_34 0 2437 (by decide +kernel)))

theorem holds14_26 : Block.ok 20 data14_26 :=
  Block.pass (b := (Block.add (Block.part data15_32 397 3601) (Block.part data15_33 0 1396))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_32 397 3601 (by decide +kernel)) (Block.ok.part holds15_33 0 1396 (by decide +kernel)))

theorem holds14_25 : Block.ok 20 data14_25 :=
  Block.pass (b := (Block.add (Block.part data15_30 3386 612) (Block.add data15_31 (Block.part data15_32 0 397)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_30 3386 612 (by decide +kernel)) (Block.ok.add holds15_31 (Block.ok.part holds15_32 0 397 (by decide +kernel))))

theorem holds14_24 : Block.ok 20 data14_24 :=
  Block.pass (b := (Block.add (Block.part data15_29 2613 1385) (Block.part data15_30 0 3386))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_29 2613 1385 (by decide +kernel)) (Block.ok.part holds15_30 0 3386 (by decide +kernel)))

theorem holds14_23 : Block.ok 20 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_28 1785 2213) (Block.part data15_29 0 2613))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_28 1785 2213 (by decide +kernel)) (Block.ok.part holds15_29 0 2613 (by decide +kernel)))

theorem holds14_22 : Block.ok 20 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_27 831 3167) (Block.part data15_28 0 1785))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_27 831 3167 (by decide +kernel)) (Block.ok.part holds15_28 0 1785 (by decide +kernel)))

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_25 3796 202) (Block.add data15_26 (Block.part data15_27 0 831)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 3796 202 (by decide +kernel)) (Block.ok.add holds15_26 (Block.ok.part holds15_27 0 831 (by decide +kernel))))

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_24 2858 1139) (Block.part data15_25 0 3796))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 2858 1139 (by decide +kernel)) (Block.ok.part holds15_25 0 3796 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_23 1898 2100) (Block.part data15_24 0 2858))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 1898 2100 (by decide +kernel)) (Block.ok.part holds15_24 0 2858 (by decide +kernel)))

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_22 1084 2914) (Block.part data15_23 0 1898))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 1084 2914 (by decide +kernel)) (Block.ok.part holds15_23 0 1898 (by decide +kernel)))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_21 146 3852) (Block.part data15_22 0 1084))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 146 3852 (by decide +kernel)) (Block.ok.part holds15_22 0 1084 (by decide +kernel)))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_19 3172 826) (Block.add data15_20 (Block.part data15_21 0 146)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 3172 826 (by decide +kernel)) (Block.ok.add holds15_20 (Block.ok.part holds15_21 0 146 (by decide +kernel))))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_18 2174 1824) (Block.part data15_19 0 3172))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 2174 1824 (by decide +kernel)) (Block.ok.part holds15_19 0 3172 (by decide +kernel)))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_17 1225 2773) (Block.part data15_18 0 2174))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 1225 2773 (by decide +kernel)) (Block.ok.part holds15_18 0 2174 (by decide +kernel)))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_16 300 3698) (Block.part data15_17 0 1225))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 300 3698 (by decide +kernel)) (Block.ok.part holds15_17 0 1225 (by decide +kernel)))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_14 3289 709) (Block.add data15_15 (Block.part data15_16 0 300)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 3289 709 (by decide +kernel)) (Block.ok.add holds15_15 (Block.ok.part holds15_16 0 300 (by decide +kernel))))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_13 2324 1674) (Block.part data15_14 0 3289))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 2324 1674 (by decide +kernel)) (Block.ok.part holds15_14 0 3289 (by decide +kernel)))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 1296 2702) (Block.part data15_13 0 2324))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 1296 2702 (by decide +kernel)) (Block.ok.part holds15_13 0 2324 (by decide +kernel)))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 373 3625) (Block.part data15_12 0 1296))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 373 3625 (by decide +kernel)) (Block.ok.part holds15_12 0 1296 (by decide +kernel)))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 3473 525) (Block.add data15_10 (Block.part data15_11 0 373)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 3473 525 (by decide +kernel)) (Block.ok.add holds15_10 (Block.ok.part holds15_11 0 373 (by decide +kernel))))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 2506 1492) (Block.part data15_9 0 3473))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 2506 1492 (by decide +kernel)) (Block.ok.part holds15_9 0 3473 (by decide +kernel)))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 1657 2341) (Block.part data15_8 0 2506))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 1657 2341 (by decide +kernel)) (Block.ok.part holds15_8 0 2506 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 689 3309) (Block.part data15_7 0 1657))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 689 3309 (by decide +kernel)) (Block.ok.part holds15_7 0 1657 (by decide +kernel)))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 3683 315) (Block.add data15_5 (Block.part data15_6 0 689)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 3683 315 (by decide +kernel)) (Block.ok.add holds15_5 (Block.ok.part holds15_6 0 689 (by decide +kernel))))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 2888 1110) (Block.part data15_4 0 3683))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 2888 1110 (by decide +kernel)) (Block.ok.part holds15_4 0 3683 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 1998 2000) (Block.part data15_3 0 2888))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 1998 2000 (by decide +kernel)) (Block.ok.part holds15_3 0 2888 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1070 2928) (Block.part data15_2 0 1998))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1070 2928 (by decide +kernel)) (Block.ok.part holds15_2 0 1998 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1070))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1070 (by decide +kernel)))

theorem holds13_29 : Block.ok 20 data13_29 :=
  Block.pass (b := (Block.add (Block.part data14_37 3277 695) data14_38)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_37 3277 695 (by decide +kernel)) holds14_38)

theorem holds13_28 : Block.ok 20 data13_28 :=
  Block.pass (b := (Block.add (Block.part data14_36 2494 1478) (Block.part data14_37 0 3277))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_36 2494 1478 (by decide +kernel)) (Block.ok.part holds14_37 0 3277 (by decide +kernel)))

theorem holds13_27 : Block.ok 20 data13_27 :=
  Block.pass (b := (Block.add (Block.part data14_35 1482 2489) (Block.part data14_36 0 2494))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_35 1482 2489 (by decide +kernel)) (Block.ok.part holds14_36 0 2494 (by decide +kernel)))
