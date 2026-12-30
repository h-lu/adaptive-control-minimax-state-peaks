module

public import PeakReview.Proofs.Edge20S011.Part00034

/-! Terminal root 20. The kernel checks every transition on 167,872 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_32 : Block.ok 20 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_33 2922 1039) (Block.part data17_34 0 3129))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 2922 1039 (by decide +kernel)) (Block.ok.part holds17_34 0 3129 (by decide +kernel)))

theorem holds16_31 : Block.ok 20 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_32 2840 1120) (Block.part data17_33 0 2922))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 2840 1120 (by decide +kernel)) (Block.ok.part holds17_33 0 2922 (by decide +kernel)))

theorem holds16_30 : Block.ok 20 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_31 2538 1423) (Block.part data17_32 0 2840))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 2538 1423 (by decide +kernel)) (Block.ok.part holds17_32 0 2840 (by decide +kernel)))

theorem holds16_29 : Block.ok 20 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_30 2082 1879) (Block.part data17_31 0 2538))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 2082 1879 (by decide +kernel)) (Block.ok.part holds17_31 0 2538 (by decide +kernel)))

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_29 1728 2232) (Block.part data17_30 0 2082))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 1728 2232 (by decide +kernel)) (Block.ok.part holds17_30 0 2082 (by decide +kernel)))

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_28 1265 2696) (Block.part data17_29 0 1728))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 1265 2696 (by decide +kernel)) (Block.ok.part holds17_29 0 1728 (by decide +kernel)))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_27 699 3262) (Block.part data17_28 0 1265))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 699 3262 (by decide +kernel)) (Block.ok.part holds17_28 0 1265 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_26 183 3778) (Block.part data17_27 0 699))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 183 3778 (by decide +kernel)) (Block.ok.part holds17_27 0 699 (by decide +kernel)))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_24 3583 378) (Block.add data17_25 (Block.part data17_26 0 183)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 3583 378 (by decide +kernel)) (Block.ok.add holds17_25 (Block.ok.part holds17_26 0 183 (by decide +kernel))))

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_23 2967 994) (Block.part data17_24 0 3583))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 2967 994 (by decide +kernel)) (Block.ok.part holds17_24 0 3583 (by decide +kernel)))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_22 2413 1547) (Block.part data17_23 0 2967))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 2413 1547 (by decide +kernel)) (Block.ok.part holds17_23 0 2967 (by decide +kernel)))

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_21 1997 1964) (Block.part data17_22 0 2413))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 1997 1964 (by decide +kernel)) (Block.ok.part holds17_22 0 2413 (by decide +kernel)))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_20 1652 2309) (Block.part data17_21 0 1997))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 1652 2309 (by decide +kernel)) (Block.ok.part holds17_21 0 1997 (by decide +kernel)))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_19 1318 2642) (Block.part data17_20 0 1652))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 1318 2642 (by decide +kernel)) (Block.ok.part holds17_20 0 1652 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_18 953 3008) (Block.part data17_19 0 1318))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 953 3008 (by decide +kernel)) (Block.ok.part holds17_19 0 1318 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_17 513 3448) (Block.part data17_18 0 953))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 513 3448 (by decide +kernel)) (Block.ok.part holds17_18 0 953 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_16 10 3950) (Block.part data17_17 0 513))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 10 3950 (by decide +kernel)) (Block.ok.part holds17_17 0 513 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_14 3609 352) (Block.add data17_15 (Block.part data17_16 0 10)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 3609 352 (by decide +kernel)) (Block.ok.add holds17_15 (Block.ok.part holds17_16 0 10 (by decide +kernel))))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_13 3568 393) (Block.part data17_14 0 3609))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 3568 393 (by decide +kernel)) (Block.ok.part holds17_14 0 3609 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_12 3507 453) (Block.part data17_13 0 3568))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3507 453 (by decide +kernel)) (Block.ok.part holds17_13 0 3568 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_11 3482 479) (Block.part data17_12 0 3507))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3482 479 (by decide +kernel)) (Block.ok.part holds17_12 0 3507 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_10 3543 418) (Block.part data17_11 0 3482))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 3543 418 (by decide +kernel)) (Block.ok.part holds17_11 0 3482 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_9 3517 443) (Block.part data17_10 0 3543))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3517 443 (by decide +kernel)) (Block.ok.part holds17_10 0 3543 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_8 3418 543) (Block.part data17_9 0 3517))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3418 543 (by decide +kernel)) (Block.ok.part holds17_9 0 3517 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_7 3232 729) (Block.part data17_8 0 3418))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3232 729 (by decide +kernel)) (Block.ok.part holds17_8 0 3418 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_6 3340 620) (Block.part data17_7 0 3232))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 3340 620 (by decide +kernel)) (Block.ok.part holds17_7 0 3232 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_5 3344 617) (Block.part data17_6 0 3340))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 3344 617 (by decide +kernel)) (Block.ok.part holds17_6 0 3340 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 3289 672) (Block.part data17_5 0 3344))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3289 672 (by decide +kernel)) (Block.ok.part holds17_5 0 3344 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 3394 566) (Block.part data17_4 0 3289))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3394 566 (by decide +kernel)) (Block.ok.part holds17_4 0 3289 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 3520 441) (Block.part data17_3 0 3394))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3520 441 (by decide +kernel)) (Block.ok.part holds17_3 0 3394 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3584 377) (Block.part data17_2 0 3520))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3584 377 (by decide +kernel)) (Block.ok.part holds17_2 0 3520 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3629 331) (Block.part data17_1 0 3584))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3629 331 (by decide +kernel)) (Block.ok.part holds17_1 0 3584 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3629)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3629 (by decide +kernel))

theorem holds15_35 : Block.ok 20 data15_35 :=
  Block.pass (b := (Block.add (Block.part data16_38 3195 815) data16_39)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_38 3195 815 (by decide +kernel)) holds16_39)

theorem holds15_34 : Block.ok 20 data15_34 :=
  Block.pass (b := (Block.add (Block.part data16_37 2549 1461) (Block.part data16_38 0 3195))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_37 2549 1461 (by decide +kernel)) (Block.ok.part holds16_38 0 3195 (by decide +kernel)))

theorem holds15_33 : Block.ok 20 data15_33 :=
  Block.pass (b := (Block.add (Block.part data16_36 2012 1999) (Block.part data16_37 0 2549))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_36 2012 1999 (by decide +kernel)) (Block.ok.part holds16_37 0 2549 (by decide +kernel)))

theorem holds15_32 : Block.ok 20 data15_32 :=
  Block.pass (b := (Block.add (Block.part data16_35 1480 2530) (Block.part data16_36 0 2012))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 1480 2530 (by decide +kernel)) (Block.ok.part holds16_36 0 2012 (by decide +kernel)))

theorem holds15_31 : Block.ok 20 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_34 946 3064) (Block.part data16_35 0 1480))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_34 946 3064 (by decide +kernel)) (Block.ok.part holds16_35 0 1480 (by decide +kernel)))

theorem holds15_30 : Block.ok 20 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_33 434 3576) (Block.part data16_34 0 946))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 434 3576 (by decide +kernel)) (Block.ok.part holds16_34 0 946 (by decide +kernel)))

theorem holds15_29 : Block.ok 20 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_31 3973 37) (Block.add data16_32 (Block.part data16_33 0 434)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 3973 37 (by decide +kernel)) (Block.ok.add holds16_32 (Block.ok.part holds16_33 0 434 (by decide +kernel))))

theorem holds15_28 : Block.ok 20 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_30 3447 563) (Block.part data16_31 0 3973))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 3447 563 (by decide +kernel)) (Block.ok.part holds16_31 0 3973 (by decide +kernel)))

theorem holds15_27 : Block.ok 20 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_29 2996 1015) (Block.part data16_30 0 3447))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 2996 1015 (by decide +kernel)) (Block.ok.part holds16_30 0 3447 (by decide +kernel)))
