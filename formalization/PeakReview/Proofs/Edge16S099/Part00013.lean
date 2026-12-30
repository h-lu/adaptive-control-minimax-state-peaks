module

public import PeakReview.Proofs.Edge16S099.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,701 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S099
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds28_14 : Block.ok 16 data28_14 :=
  Block.pass (b := (Block.add (Block.part data29_9 3449 493) (Block.part data29_10 0 2552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_9 3449 493 (by decide +kernel)) (Block.ok.part holds29_10 0 2552 (by decide +kernel)))

theorem holds28_13 : Block.ok 16 data28_13 :=
  Block.pass (b := (Block.part data29_9 472 2977)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_9 472 2977 (by decide +kernel))

theorem holds28_12 : Block.ok 16 data28_12 :=
  Block.pass (b := (Block.add (Block.part data29_8 1266 2676) (Block.part data29_9 0 472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_8 1266 2676 (by decide +kernel)) (Block.ok.part holds29_9 0 472 (by decide +kernel)))

theorem holds28_11 : Block.ok 16 data28_11 :=
  Block.pass (b := (Block.add (Block.part data29_7 2355 1588) (Block.part data29_8 0 1266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_7 2355 1588 (by decide +kernel)) (Block.ok.part holds29_8 0 1266 (by decide +kernel)))

theorem holds28_10 : Block.ok 16 data28_10 :=
  Block.pass (b := (Block.add (Block.part data29_6 3472 470) (Block.part data29_7 0 2355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_6 3472 470 (by decide +kernel)) (Block.ok.part holds29_7 0 2355 (by decide +kernel)))

theorem holds28_9 : Block.ok 16 data28_9 :=
  Block.pass (b := (Block.part data29_6 586 2886)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_6 586 2886 (by decide +kernel))

theorem holds28_8 : Block.ok 16 data28_8 :=
  Block.pass (b := (Block.add (Block.part data29_5 2189 1753) (Block.part data29_6 0 586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_5 2189 1753 (by decide +kernel)) (Block.ok.part holds29_6 0 586 (by decide +kernel)))

theorem holds28_7 : Block.ok 16 data28_7 :=
  Block.pass (b := (Block.add (Block.part data29_4 3247 695) (Block.part data29_5 0 2189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_4 3247 695 (by decide +kernel)) (Block.ok.part holds29_5 0 2189 (by decide +kernel)))

theorem holds28_6 : Block.ok 16 data28_6 :=
  Block.pass (b := (Block.part data29_4 49 3198)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_4 49 3198 (by decide +kernel))

theorem holds28_5 : Block.ok 16 data28_5 :=
  Block.pass (b := (Block.add (Block.part data29_3 761 3181) (Block.part data29_4 0 49))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_3 761 3181 (by decide +kernel)) (Block.ok.part holds29_4 0 49 (by decide +kernel)))

theorem holds28_4 : Block.ok 16 data28_4 :=
  Block.pass (b := (Block.add (Block.part data29_2 1840 2102) (Block.part data29_3 0 761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_2 1840 2102 (by decide +kernel)) (Block.ok.part holds29_3 0 761 (by decide +kernel)))

theorem holds28_3 : Block.ok 16 data28_3 :=
  Block.pass (b := (Block.add (Block.part data29_1 3277 665) (Block.part data29_2 0 1840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 3277 665 (by decide +kernel)) (Block.ok.part holds29_2 0 1840 (by decide +kernel)))

theorem holds28_2 : Block.ok 16 data28_2 :=
  Block.pass (b := (Block.part data29_1 587 2690)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_1 587 2690 (by decide +kernel))

theorem holds28_1 : Block.ok 16 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_0 2007 1935) (Block.part data29_1 0 587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 2007 1935 (by decide +kernel)) (Block.ok.part holds29_1 0 587 (by decide +kernel)))

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 2007)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 2007 (by decide +kernel))

theorem holds27_40 : Block.ok 16 data27_40 :=
  Block.pass (b := (Block.part data28_32 269 3761)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_32 269 3761 (by decide +kernel))

theorem holds27_39 : Block.ok 16 data27_39 :=
  Block.pass (b := (Block.add (Block.part data28_31 593 3437) (Block.part data28_32 0 269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_31 593 3437 (by decide +kernel)) (Block.ok.part holds28_32 0 269 (by decide +kernel)))

theorem holds27_38 : Block.ok 16 data27_38 :=
  Block.pass (b := (Block.add (Block.part data28_30 1051 2979) (Block.part data28_31 0 593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_30 1051 2979 (by decide +kernel)) (Block.ok.part holds28_31 0 593 (by decide +kernel)))

theorem holds27_37 : Block.ok 16 data27_37 :=
  Block.pass (b := (Block.add (Block.part data28_29 1615 2415) (Block.part data28_30 0 1051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_29 1615 2415 (by decide +kernel)) (Block.ok.part holds28_30 0 1051 (by decide +kernel)))

theorem holds27_36 : Block.ok 16 data27_36 :=
  Block.pass (b := (Block.add (Block.part data28_28 2157 1873) (Block.part data28_29 0 1615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_28 2157 1873 (by decide +kernel)) (Block.ok.part holds28_29 0 1615 (by decide +kernel)))

theorem holds27_35 : Block.ok 16 data27_35 :=
  Block.pass (b := (Block.add (Block.part data28_27 2701 1329) (Block.part data28_28 0 2157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_27 2701 1329 (by decide +kernel)) (Block.ok.part holds28_28 0 2157 (by decide +kernel)))

theorem holds27_34 : Block.ok 16 data27_34 :=
  Block.pass (b := (Block.add (Block.part data28_26 3182 847) (Block.part data28_27 0 2701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_26 3182 847 (by decide +kernel)) (Block.ok.part holds28_27 0 2701 (by decide +kernel)))

theorem holds27_33 : Block.ok 16 data27_33 :=
  Block.pass (b := (Block.add (Block.part data28_25 3687 343) (Block.part data28_26 0 3182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_25 3687 343 (by decide +kernel)) (Block.ok.part holds28_26 0 3182 (by decide +kernel)))

theorem holds27_32 : Block.ok 16 data27_32 :=
  Block.pass (b := (Block.part data28_25 179 3508)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_25 179 3508 (by decide +kernel))

theorem holds27_31 : Block.ok 16 data27_31 :=
  Block.pass (b := (Block.add (Block.part data28_24 773 3257) (Block.part data28_25 0 179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_24 773 3257 (by decide +kernel)) (Block.ok.part holds28_25 0 179 (by decide +kernel)))

theorem holds27_30 : Block.ok 16 data27_30 :=
  Block.pass (b := (Block.add (Block.part data28_23 1325 2705) (Block.part data28_24 0 773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_23 1325 2705 (by decide +kernel)) (Block.ok.part holds28_24 0 773 (by decide +kernel)))

theorem holds27_29 : Block.ok 16 data27_29 :=
  Block.pass (b := (Block.add (Block.part data28_22 1938 2092) (Block.part data28_23 0 1325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_22 1938 2092 (by decide +kernel)) (Block.ok.part holds28_23 0 1325 (by decide +kernel)))

theorem holds27_28 : Block.ok 16 data27_28 :=
  Block.pass (b := (Block.add (Block.part data28_21 2484 1546) (Block.part data28_22 0 1938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_21 2484 1546 (by decide +kernel)) (Block.ok.part holds28_22 0 1938 (by decide +kernel)))

theorem holds27_27 : Block.ok 16 data27_27 :=
  Block.pass (b := (Block.add (Block.part data28_20 3047 983) (Block.part data28_21 0 2484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_20 3047 983 (by decide +kernel)) (Block.ok.part holds28_21 0 2484 (by decide +kernel)))

theorem holds27_26 : Block.ok 16 data27_26 :=
  Block.pass (b := (Block.add (Block.part data28_19 3694 335) (Block.part data28_20 0 3047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_19 3694 335 (by decide +kernel)) (Block.ok.part holds28_20 0 3047 (by decide +kernel)))

theorem holds27_25 : Block.ok 16 data27_25 :=
  Block.pass (b := (Block.part data28_19 305 3389)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_19 305 3389 (by decide +kernel))

theorem holds27_24 : Block.ok 16 data27_24 :=
  Block.pass (b := (Block.add (Block.part data28_18 983 3047) (Block.part data28_19 0 305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_18 983 3047 (by decide +kernel)) (Block.ok.part holds28_19 0 305 (by decide +kernel)))

theorem holds27_23 : Block.ok 16 data27_23 :=
  Block.pass (b := (Block.add (Block.part data28_17 1811 2219) (Block.part data28_18 0 983))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_17 1811 2219 (by decide +kernel)) (Block.ok.part holds28_18 0 983 (by decide +kernel)))

theorem holds27_22 : Block.ok 16 data27_22 :=
  Block.pass (b := (Block.add (Block.part data28_16 2650 1380) (Block.part data28_17 0 1811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_16 2650 1380 (by decide +kernel)) (Block.ok.part holds28_17 0 1811 (by decide +kernel)))

theorem holds27_21 : Block.ok 16 data27_21 :=
  Block.pass (b := (Block.add (Block.part data28_15 3657 373) (Block.part data28_16 0 2650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_15 3657 373 (by decide +kernel)) (Block.ok.part holds28_16 0 2650 (by decide +kernel)))

theorem holds27_20 : Block.ok 16 data27_20 :=
  Block.pass (b := (Block.part data28_15 595 3062)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_15 595 3062 (by decide +kernel))

theorem holds27_19 : Block.ok 16 data27_19 :=
  Block.pass (b := (Block.add (Block.part data28_14 1561 2469) (Block.part data28_15 0 595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_14 1561 2469 (by decide +kernel)) (Block.ok.part holds28_15 0 595 (by decide +kernel)))

theorem holds27_18 : Block.ok 16 data27_18 :=
  Block.pass (b := (Block.add (Block.part data28_13 2334 1695) (Block.part data28_14 0 1561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_13 2334 1695 (by decide +kernel)) (Block.ok.part holds28_14 0 1561 (by decide +kernel)))

theorem holds27_17 : Block.ok 16 data27_17 :=
  Block.pass (b := (Block.add (Block.part data28_12 3116 914) (Block.part data28_13 0 2334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_12 3116 914 (by decide +kernel)) (Block.ok.part holds28_13 0 2334 (by decide +kernel)))

theorem holds27_16 : Block.ok 16 data27_16 :=
  Block.pass (b := (Block.add (Block.part data28_11 3777 253) (Block.part data28_12 0 3116))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_11 3777 253 (by decide +kernel)) (Block.ok.part holds28_12 0 3116 (by decide +kernel)))

theorem holds27_15 : Block.ok 16 data27_15 :=
  Block.pass (b := (Block.part data28_11 248 3529)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_11 248 3529 (by decide +kernel))

theorem holds27_14 : Block.ok 16 data27_14 :=
  Block.pass (b := (Block.add (Block.part data28_10 861 3169) (Block.part data28_11 0 248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_10 861 3169 (by decide +kernel)) (Block.ok.part holds28_11 0 248 (by decide +kernel)))
