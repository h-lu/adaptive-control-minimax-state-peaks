module

public import PeakReview.Proofs.Edge16S110S011.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,371 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.add (Block.part data9_19 1458 2539) (Block.part data9_20 0 674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 1458 2539 (by decide +kernel)) (Block.ok.part holds9_20 0 674 (by decide +kernel)))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.add (Block.part data9_18 2524 1472) (Block.part data9_19 0 1458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 2524 1472 (by decide +kernel)) (Block.ok.part holds9_19 0 1458 (by decide +kernel)))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_17 3447 550) (Block.part data9_18 0 2524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 3447 550 (by decide +kernel)) (Block.ok.part holds9_18 0 2524 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.part data9_17 406 3041)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_17 406 3041 (by decide +kernel))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.add (Block.part data9_16 1320 2677) (Block.part data9_17 0 406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 1320 2677 (by decide +kernel)) (Block.ok.part holds9_17 0 406 (by decide +kernel)))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_15 2206 1790) (Block.part data9_16 0 1320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 2206 1790 (by decide +kernel)) (Block.ok.part holds9_16 0 1320 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_14 3096 901) (Block.part data9_15 0 2206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 3096 901 (by decide +kernel)) (Block.ok.part holds9_15 0 2206 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.part data9_14 51 3045)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_14 51 3045 (by decide +kernel))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_13 1096 2901) (Block.part data9_14 0 51))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 1096 2901 (by decide +kernel)) (Block.ok.part holds9_14 0 51 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_12 2075 1921) (Block.part data9_13 0 1096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 2075 1921 (by decide +kernel)) (Block.ok.part holds9_13 0 1096 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_11 2949 1048) (Block.part data9_12 0 2075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 2949 1048 (by decide +kernel)) (Block.ok.part holds9_12 0 2075 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_10 3829 168) (Block.part data9_11 0 2949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 3829 168 (by decide +kernel)) (Block.ok.part holds9_11 0 2949 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.part data9_10 780 3049)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_10 780 3049 (by decide +kernel))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_9 1691 2305) (Block.part data9_10 0 780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 1691 2305 (by decide +kernel)) (Block.ok.part holds9_10 0 780 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_8 2660 1337) (Block.part data9_9 0 1691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 2660 1337 (by decide +kernel)) (Block.ok.part holds9_9 0 1691 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_7 3724 273) (Block.part data9_8 0 2660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 3724 273 (by decide +kernel)) (Block.ok.part holds9_8 0 2660 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_7 767 2957)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_7 767 2957 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_6 1741 2255) (Block.part data9_7 0 767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1741 2255 (by decide +kernel)) (Block.ok.part holds9_7 0 767 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_5 2971 1026) (Block.part data9_6 0 1741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2971 1026 (by decide +kernel)) (Block.ok.part holds9_6 0 1741 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_5 163 2808)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 163 2808 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 1411 2586) (Block.part data9_5 0 163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 1411 2586 (by decide +kernel)) (Block.ok.part holds9_5 0 163 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 2498 1498) (Block.part data9_4 0 1411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2498 1498 (by decide +kernel)) (Block.ok.part holds9_4 0 1411 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 3475 522) (Block.part data9_3 0 2498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 3475 522 (by decide +kernel)) (Block.ok.part holds9_3 0 2498 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_2 387 3088)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 387 3088 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 1424 2573) (Block.part data9_2 0 387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1424 2573 (by decide +kernel)) (Block.ok.part holds9_2 0 387 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2630 1366) (Block.part data9_1 0 1424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2630 1366 (by decide +kernel)) (Block.ok.part holds9_1 0 1424 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2630)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2630 (by decide +kernel))

theorem holds7_41 : Block.ok 16 data7_41 :=
  Block.pass (b := (Block.add (Block.part data8_39 3656 373) data8_40)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_39 3656 373 (by decide +kernel)) holds8_40)

theorem holds7_40 : Block.ok 16 data7_40 :=
  Block.pass (b := (Block.add (Block.part data8_38 3461 567) (Block.part data8_39 0 3656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_38 3461 567 (by decide +kernel)) (Block.ok.part holds8_39 0 3656 (by decide +kernel)))

theorem holds7_39 : Block.ok 16 data7_39 :=
  Block.pass (b := (Block.add (Block.part data8_37 3440 589) (Block.part data8_38 0 3461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_37 3440 589 (by decide +kernel)) (Block.ok.part holds8_38 0 3461 (by decide +kernel)))

theorem holds7_38 : Block.ok 16 data7_38 :=
  Block.pass (b := (Block.add (Block.part data8_36 3303 726) (Block.part data8_37 0 3440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_36 3303 726 (by decide +kernel)) (Block.ok.part holds8_37 0 3440 (by decide +kernel)))

theorem holds7_37 : Block.ok 16 data7_37 :=
  Block.pass (b := (Block.add (Block.part data8_35 3312 716) (Block.part data8_36 0 3303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_35 3312 716 (by decide +kernel)) (Block.ok.part holds8_36 0 3303 (by decide +kernel)))

theorem holds7_36 : Block.ok 16 data7_36 :=
  Block.pass (b := (Block.add (Block.part data8_34 3294 735) (Block.part data8_35 0 3312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_34 3294 735 (by decide +kernel)) (Block.ok.part holds8_35 0 3312 (by decide +kernel)))

theorem holds7_35 : Block.ok 16 data7_35 :=
  Block.pass (b := (Block.add (Block.part data8_33 3354 675) (Block.part data8_34 0 3294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_33 3354 675 (by decide +kernel)) (Block.ok.part holds8_34 0 3294 (by decide +kernel)))

theorem holds7_34 : Block.ok 16 data7_34 :=
  Block.pass (b := (Block.add (Block.part data8_32 3265 763) (Block.part data8_33 0 3354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_32 3265 763 (by decide +kernel)) (Block.ok.part holds8_33 0 3354 (by decide +kernel)))

theorem holds7_33 : Block.ok 16 data7_33 :=
  Block.pass (b := (Block.add (Block.part data8_31 3292 737) (Block.part data8_32 0 3265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_31 3292 737 (by decide +kernel)) (Block.ok.part holds8_32 0 3265 (by decide +kernel)))

theorem holds7_32 : Block.ok 16 data7_32 :=
  Block.pass (b := (Block.add (Block.part data8_30 3351 677) (Block.part data8_31 0 3292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_30 3351 677 (by decide +kernel)) (Block.ok.part holds8_31 0 3292 (by decide +kernel)))

theorem holds7_31 : Block.ok 16 data7_31 :=
  Block.pass (b := (Block.add (Block.part data8_29 3368 661) (Block.part data8_30 0 3351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_29 3368 661 (by decide +kernel)) (Block.ok.part holds8_30 0 3351 (by decide +kernel)))

theorem holds7_30 : Block.ok 16 data7_30 :=
  Block.pass (b := (Block.add (Block.part data8_28 3336 693) (Block.part data8_29 0 3368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_28 3336 693 (by decide +kernel)) (Block.ok.part holds8_29 0 3368 (by decide +kernel)))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.add (Block.part data8_27 3412 616) (Block.part data8_28 0 3336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_27 3412 616 (by decide +kernel)) (Block.ok.part holds8_28 0 3336 (by decide +kernel)))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_26 3493 536) (Block.part data8_27 0 3412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_26 3493 536 (by decide +kernel)) (Block.ok.part holds8_27 0 3412 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_25 3671 358) (Block.part data8_26 0 3493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_25 3671 358 (by decide +kernel)) (Block.ok.part holds8_26 0 3493 (by decide +kernel)))
