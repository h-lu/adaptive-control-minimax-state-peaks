module

public import PeakReview.Proofs.Edge20S010.Part00020

/-! Terminal root 20. The kernel checks every transition on 166,359 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3476)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3476 (by decide +kernel))

theorem holds19_33 : Block.ok 20 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_28 3808 209) data20_29)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 3808 209 (by decide +kernel)) holds20_29)

theorem holds19_32 : Block.ok 20 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_27 3907 110) (Block.part data20_28 0 3808))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 3907 110 (by decide +kernel)) (Block.ok.part holds20_28 0 3808 (by decide +kernel)))

theorem holds19_31 : Block.ok 20 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_26 3961 55) (Block.part data20_27 0 3907))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 3961 55 (by decide +kernel)) (Block.ok.part holds20_27 0 3907 (by decide +kernel)))

theorem holds19_30 : Block.ok 20 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_25 4014 3) (Block.part data20_26 0 3961))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 4014 3 (by decide +kernel)) (Block.ok.part holds20_26 0 3961 (by decide +kernel)))

theorem holds19_29 : Block.ok 20 data19_29 :=
  Block.pass (b := (Block.part data20_25 134 3880)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_25 134 3880 (by decide +kernel))

theorem holds19_28 : Block.ok 20 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_24 295 3722) (Block.part data20_25 0 134))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 295 3722 (by decide +kernel)) (Block.ok.part holds20_25 0 134 (by decide +kernel)))

theorem holds19_27 : Block.ok 20 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_23 415 3601) (Block.part data20_24 0 295))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 415 3601 (by decide +kernel)) (Block.ok.part holds20_24 0 295 (by decide +kernel)))

theorem holds19_26 : Block.ok 20 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_22 508 3509) (Block.part data20_23 0 415))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 508 3509 (by decide +kernel)) (Block.ok.part holds20_23 0 415 (by decide +kernel)))

theorem holds19_25 : Block.ok 20 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_21 482 3535) (Block.part data20_22 0 508))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 482 3535 (by decide +kernel)) (Block.ok.part holds20_22 0 508 (by decide +kernel)))

theorem holds19_24 : Block.ok 20 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_20 575 3441) (Block.part data20_21 0 482))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 575 3441 (by decide +kernel)) (Block.ok.part holds20_21 0 482 (by decide +kernel)))

theorem holds19_23 : Block.ok 20 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_19 632 3385) (Block.part data20_20 0 575))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 632 3385 (by decide +kernel)) (Block.ok.part holds20_20 0 575 (by decide +kernel)))

theorem holds19_22 : Block.ok 20 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_18 758 3259) (Block.part data20_19 0 632))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 758 3259 (by decide +kernel)) (Block.ok.part holds20_19 0 632 (by decide +kernel)))

theorem holds19_21 : Block.ok 20 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_17 1063 2954) (Block.part data20_18 0 758))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 1063 2954 (by decide +kernel)) (Block.ok.part holds20_18 0 758 (by decide +kernel)))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_16 1367 2649) (Block.part data20_17 0 1063))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 1367 2649 (by decide +kernel)) (Block.ok.part holds20_17 0 1063 (by decide +kernel)))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_15 1798 2219) (Block.part data20_16 0 1367))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 1798 2219 (by decide +kernel)) (Block.ok.part holds20_16 0 1367 (by decide +kernel)))

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_14 2207 1810) (Block.part data20_15 0 1798))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2207 1810 (by decide +kernel)) (Block.ok.part holds20_15 0 1798 (by decide +kernel)))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_13 2891 1125) (Block.part data20_14 0 2207))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2891 1125 (by decide +kernel)) (Block.ok.part holds20_14 0 2207 (by decide +kernel)))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_12 3735 282) (Block.part data20_13 0 2891))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 3735 282 (by decide +kernel)) (Block.ok.part holds20_13 0 2891 (by decide +kernel)))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.part data20_12 446 3289)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_12 446 3289 (by decide +kernel))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_11 1292 2725) (Block.part data20_12 0 446))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1292 2725 (by decide +kernel)) (Block.ok.part holds20_12 0 446 (by decide +kernel)))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_10 2212 1804) (Block.part data20_11 0 1292))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 2212 1804 (by decide +kernel)) (Block.ok.part holds20_11 0 1292 (by decide +kernel)))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_9 3272 745) (Block.part data20_10 0 2212))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3272 745 (by decide +kernel)) (Block.ok.part holds20_10 0 2212 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.part data20_9 374 2898)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_9 374 2898 (by decide +kernel))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_8 1503 2514) (Block.part data20_9 0 374))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1503 2514 (by decide +kernel)) (Block.ok.part holds20_9 0 374 (by decide +kernel)))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_7 2562 1455) (Block.part data20_8 0 1503))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2562 1455 (by decide +kernel)) (Block.ok.part holds20_8 0 1503 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_6 3605 411) (Block.part data20_7 0 2562))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 3605 411 (by decide +kernel)) (Block.ok.part holds20_7 0 2562 (by decide +kernel)))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.part data20_6 492 3113)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_6 492 3113 (by decide +kernel))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 1292 2725) (Block.part data20_6 0 492))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1292 2725 (by decide +kernel)) (Block.ok.part holds20_6 0 492 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 2012 2005) (Block.part data20_5 0 1292))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2012 2005 (by decide +kernel)) (Block.ok.part holds20_5 0 1292 (by decide +kernel)))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2514 1502) (Block.part data20_4 0 2012))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2514 1502 (by decide +kernel)) (Block.ok.part holds20_4 0 2012 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 3003 1014) (Block.part data20_3 0 2514))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 3003 1014 (by decide +kernel)) (Block.ok.part holds20_3 0 2514 (by decide +kernel)))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 3447 570) (Block.part data20_2 0 3003))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3447 570 (by decide +kernel)) (Block.ok.part holds20_2 0 3003 (by decide +kernel)))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3792 224) (Block.part data20_1 0 3447))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3792 224 (by decide +kernel)) (Block.ok.part holds20_1 0 3447 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3792)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3792 (by decide +kernel))

theorem holds18_35 : Block.ok 20 data18_35 :=
  Block.pass (b := (Block.part data19_33 47 3919)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_33 47 3919 (by decide +kernel))

theorem holds18_34 : Block.ok 20 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_32 111 3855) (Block.part data19_33 0 47))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 111 3855 (by decide +kernel)) (Block.ok.part holds19_33 0 47 (by decide +kernel)))

theorem holds18_33 : Block.ok 20 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_31 80 3886) (Block.part data19_32 0 111))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 80 3886 (by decide +kernel)) (Block.ok.part holds19_32 0 111 (by decide +kernel)))

theorem holds18_32 : Block.ok 20 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_30 195 3771) (Block.part data19_31 0 80))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 195 3771 (by decide +kernel)) (Block.ok.part holds19_31 0 80 (by decide +kernel)))

theorem holds18_31 : Block.ok 20 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_29 326 3640) (Block.part data19_30 0 195))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 326 3640 (by decide +kernel)) (Block.ok.part holds19_30 0 195 (by decide +kernel)))

theorem holds18_30 : Block.ok 20 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_28 460 3505) (Block.part data19_29 0 326))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 460 3505 (by decide +kernel)) (Block.ok.part holds19_29 0 326 (by decide +kernel)))

theorem holds18_29 : Block.ok 20 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_27 626 3340) (Block.part data19_28 0 460))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 626 3340 (by decide +kernel)) (Block.ok.part holds19_28 0 460 (by decide +kernel)))
