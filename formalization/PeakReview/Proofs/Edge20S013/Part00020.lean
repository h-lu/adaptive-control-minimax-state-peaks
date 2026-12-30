module

public import PeakReview.Proofs.Edge20S013.Part00013

/-! Terminal root 20. The kernel checks every transition on 168,953 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_43 : Block.ok 20 data19_43 :=
  Block.pass (b := (Block.part data20_33 571 2545)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_33 571 2545 (by decide +kernel))

theorem holds19_42 : Block.ok 20 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_32 1836 2100) (Block.part data20_33 0 571))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 1836 2100 (by decide +kernel)) (Block.ok.part holds20_33 0 571 (by decide +kernel)))

theorem holds19_41 : Block.ok 20 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_31 3009 927) (Block.part data20_32 0 1836))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 3009 927 (by decide +kernel)) (Block.ok.part holds20_32 0 1836 (by decide +kernel)))

theorem holds19_40 : Block.ok 20 data19_40 :=
  Block.pass (b := (Block.part data20_31 253 2756)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_31 253 2756 (by decide +kernel))

theorem holds19_39 : Block.ok 20 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_30 1417 2519) (Block.part data20_31 0 253))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 1417 2519 (by decide +kernel)) (Block.ok.part holds20_31 0 253 (by decide +kernel)))

theorem holds19_38 : Block.ok 20 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_29 2597 1338) (Block.part data20_30 0 1417))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 2597 1338 (by decide +kernel)) (Block.ok.part holds20_30 0 1417 (by decide +kernel)))

theorem holds19_37 : Block.ok 20 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_28 3705 231) (Block.part data20_29 0 2597))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 3705 231 (by decide +kernel)) (Block.ok.part holds20_29 0 2597 (by decide +kernel)))

theorem holds19_36 : Block.ok 20 data19_36 :=
  Block.pass (b := (Block.part data20_28 580 3125)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_28 580 3125 (by decide +kernel))

theorem holds19_35 : Block.ok 20 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_27 1247 2689) (Block.part data20_28 0 580))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 1247 2689 (by decide +kernel)) (Block.ok.part holds20_28 0 580 (by decide +kernel)))

theorem holds19_34 : Block.ok 20 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_26 1892 2044) (Block.part data20_27 0 1247))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 1892 2044 (by decide +kernel)) (Block.ok.part holds20_27 0 1247 (by decide +kernel)))

theorem holds19_33 : Block.ok 20 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_25 2604 1332) (Block.part data20_26 0 1892))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 2604 1332 (by decide +kernel)) (Block.ok.part holds20_26 0 1892 (by decide +kernel)))

theorem holds19_32 : Block.ok 20 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_24 3313 623) (Block.part data20_25 0 2604))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 3313 623 (by decide +kernel)) (Block.ok.part holds20_25 0 2604 (by decide +kernel)))

theorem holds19_31 : Block.ok 20 data19_31 :=
  Block.pass (b := (Block.part data20_24 92 3221)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_24 92 3221 (by decide +kernel))

theorem holds19_30 : Block.ok 20 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_23 769 3166) (Block.part data20_24 0 92))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 769 3166 (by decide +kernel)) (Block.ok.part holds20_24 0 92 (by decide +kernel)))

theorem holds19_29 : Block.ok 20 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_22 1546 2390) (Block.part data20_23 0 769))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 1546 2390 (by decide +kernel)) (Block.ok.part holds20_23 0 769 (by decide +kernel)))

theorem holds19_28 : Block.ok 20 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_21 2342 1594) (Block.part data20_22 0 1546))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 2342 1594 (by decide +kernel)) (Block.ok.part holds20_22 0 1546 (by decide +kernel)))

theorem holds19_27 : Block.ok 20 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_20 3230 706) (Block.part data20_21 0 2342))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 3230 706 (by decide +kernel)) (Block.ok.part holds20_21 0 2342 (by decide +kernel)))

theorem holds19_26 : Block.ok 20 data19_26 :=
  Block.pass (b := (Block.part data20_20 109 3121)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_20 109 3121 (by decide +kernel))

theorem holds19_25 : Block.ok 20 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_19 827 3109) (Block.part data20_20 0 109))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 827 3109 (by decide +kernel)) (Block.ok.part holds20_20 0 109 (by decide +kernel)))

theorem holds19_24 : Block.ok 20 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_18 1580 2356) (Block.part data20_19 0 827))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 1580 2356 (by decide +kernel)) (Block.ok.part holds20_19 0 827 (by decide +kernel)))

theorem holds19_23 : Block.ok 20 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_17 2164 1771) (Block.part data20_18 0 1580))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 2164 1771 (by decide +kernel)) (Block.ok.part holds20_18 0 1580 (by decide +kernel)))

theorem holds19_22 : Block.ok 20 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_16 2724 1212) (Block.part data20_17 0 2164))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2724 1212 (by decide +kernel)) (Block.ok.part holds20_17 0 2164 (by decide +kernel)))

theorem holds19_21 : Block.ok 20 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_15 3158 778) (Block.part data20_16 0 2724))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3158 778 (by decide +kernel)) (Block.ok.part holds20_16 0 2724 (by decide +kernel)))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_14 3729 207) (Block.part data20_15 0 3158))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 3729 207 (by decide +kernel)) (Block.ok.part holds20_15 0 3158 (by decide +kernel)))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.part data20_14 355 3374)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_14 355 3374 (by decide +kernel))

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_13 883 3053) (Block.part data20_14 0 355))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 883 3053 (by decide +kernel)) (Block.ok.part holds20_14 0 355 (by decide +kernel)))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_12 1379 2557) (Block.part data20_13 0 883))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 1379 2557 (by decide +kernel)) (Block.ok.part holds20_13 0 883 (by decide +kernel)))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_11 1988 1947) (Block.part data20_12 0 1379))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1988 1947 (by decide +kernel)) (Block.ok.part holds20_12 0 1379 (by decide +kernel)))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_10 2516 1420) (Block.part data20_11 0 1988))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 2516 1420 (by decide +kernel)) (Block.ok.part holds20_11 0 1988 (by decide +kernel)))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_9 3271 665) (Block.part data20_10 0 2516))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3271 665 (by decide +kernel)) (Block.ok.part holds20_10 0 2516 (by decide +kernel)))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.part data20_9 115 3156)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_9 115 3156 (by decide +kernel))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_8 911 3025) (Block.part data20_9 0 115))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 911 3025 (by decide +kernel)) (Block.ok.part holds20_9 0 115 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_7 1779 2157) (Block.part data20_8 0 911))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1779 2157 (by decide +kernel)) (Block.ok.part holds20_8 0 911 (by decide +kernel)))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_6 2694 1242) (Block.part data20_7 0 1779))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2694 1242 (by decide +kernel)) (Block.ok.part holds20_7 0 1779 (by decide +kernel)))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_5 3834 101) (Block.part data20_6 0 2694))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3834 101 (by decide +kernel)) (Block.ok.part holds20_6 0 2694 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.part data20_5 1045 2789)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_5 1045 2789 (by decide +kernel))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_4 2441 1495) (Block.part data20_5 0 1045))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2441 1495 (by decide +kernel)) (Block.ok.part holds20_5 0 1045 (by decide +kernel)))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_3 3862 74) (Block.part data20_4 0 2441))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 3862 74 (by decide +kernel)) (Block.ok.part holds20_4 0 2441 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.part data20_3 1343 2519)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_3 1343 2519 (by decide +kernel))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 2826 1110) (Block.part data20_3 0 1343))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2826 1110 (by decide +kernel)) (Block.ok.part holds20_3 0 1343 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.part data20_2 253 2573)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_2 253 2573 (by decide +kernel))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 1570 2366) (Block.part data20_2 0 253))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1570 2366 (by decide +kernel)) (Block.ok.part holds20_2 0 253 (by decide +kernel)))
