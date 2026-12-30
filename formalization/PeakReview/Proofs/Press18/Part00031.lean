module

public import PeakReview.Proofs.Press18.Part00025

/-! Terminal root 18. The kernel checks every transition on 145,717 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press18
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds29_26 : Block.ok 18 data29_26 :=
  Block.pass (b := (Block.add (Block.part data30_22 3529 538) (Block.part data30_23 0 3007))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_22 3529 538 (by decide +kernel)) (Block.ok.part holds30_23 0 3007 (by decide +kernel)))

theorem holds29_25 : Block.ok 18 data29_25 :=
  Block.pass (b := (Block.add (Block.part data30_21 3963 105) (Block.part data30_22 0 3529))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_21 3963 105 (by decide +kernel)) (Block.ok.part holds30_22 0 3529 (by decide +kernel)))

theorem holds29_24 : Block.ok 18 data29_24 :=
  Block.pass (b := (Block.part data30_21 274 3689)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_21 274 3689 (by decide +kernel))

theorem holds29_23 : Block.ok 18 data29_23 :=
  Block.pass (b := (Block.add (Block.part data30_20 875 3192) (Block.part data30_21 0 274))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_20 875 3192 (by decide +kernel)) (Block.ok.part holds30_21 0 274 (by decide +kernel)))

theorem holds29_22 : Block.ok 18 data29_22 :=
  Block.pass (b := (Block.add (Block.part data30_19 1415 2653) (Block.part data30_20 0 875))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_19 1415 2653 (by decide +kernel)) (Block.ok.part holds30_20 0 875 (by decide +kernel)))

theorem holds29_21 : Block.ok 18 data29_21 :=
  Block.pass (b := (Block.add (Block.part data30_18 2032 2035) (Block.part data30_19 0 1415))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_18 2032 2035 (by decide +kernel)) (Block.ok.part holds30_19 0 1415 (by decide +kernel)))

theorem holds29_20 : Block.ok 18 data29_20 :=
  Block.pass (b := (Block.add (Block.part data30_17 2503 1565) (Block.part data30_18 0 2032))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_17 2503 1565 (by decide +kernel)) (Block.ok.part holds30_18 0 2032 (by decide +kernel)))

theorem holds29_19 : Block.ok 18 data29_19 :=
  Block.pass (b := (Block.add (Block.part data30_16 2937 1130) (Block.part data30_17 0 2503))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_16 2937 1130 (by decide +kernel)) (Block.ok.part holds30_17 0 2503 (by decide +kernel)))

theorem holds29_18 : Block.ok 18 data29_18 :=
  Block.pass (b := (Block.add (Block.part data30_15 3405 663) (Block.part data30_16 0 2937))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_15 3405 663 (by decide +kernel)) (Block.ok.part holds30_16 0 2937 (by decide +kernel)))

theorem holds29_17 : Block.ok 18 data29_17 :=
  Block.pass (b := (Block.add (Block.part data30_14 3771 296) (Block.part data30_15 0 3405))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_14 3771 296 (by decide +kernel)) (Block.ok.part holds30_15 0 3405 (by decide +kernel)))

theorem holds29_16 : Block.ok 18 data29_16 :=
  Block.pass (b := (Block.part data30_14 48 3723)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_14 48 3723 (by decide +kernel))

theorem holds29_15 : Block.ok 18 data29_15 :=
  Block.pass (b := (Block.add (Block.part data30_13 442 3626) (Block.part data30_14 0 48))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_13 442 3626 (by decide +kernel)) (Block.ok.part holds30_14 0 48 (by decide +kernel)))

theorem holds29_14 : Block.ok 18 data29_14 :=
  Block.pass (b := (Block.add (Block.part data30_12 786 3281) (Block.part data30_13 0 442))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_12 786 3281 (by decide +kernel)) (Block.ok.part holds30_13 0 442 (by decide +kernel)))

theorem holds29_13 : Block.ok 18 data29_13 :=
  Block.pass (b := (Block.add (Block.part data30_11 1148 2920) (Block.part data30_12 0 786))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_11 1148 2920 (by decide +kernel)) (Block.ok.part holds30_12 0 786 (by decide +kernel)))

theorem holds29_12 : Block.ok 18 data29_12 :=
  Block.pass (b := (Block.add (Block.part data30_10 1578 2489) (Block.part data30_11 0 1148))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_10 1578 2489 (by decide +kernel)) (Block.ok.part holds30_11 0 1148 (by decide +kernel)))

theorem holds29_11 : Block.ok 18 data29_11 :=
  Block.pass (b := (Block.add (Block.part data30_9 1899 2169) (Block.part data30_10 0 1578))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_9 1899 2169 (by decide +kernel)) (Block.ok.part holds30_10 0 1578 (by decide +kernel)))

theorem holds29_10 : Block.ok 18 data29_10 :=
  Block.pass (b := (Block.add (Block.part data30_8 2283 1784) (Block.part data30_9 0 1899))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_8 2283 1784 (by decide +kernel)) (Block.ok.part holds30_9 0 1899 (by decide +kernel)))

theorem holds29_9 : Block.ok 18 data29_9 :=
  Block.pass (b := (Block.add (Block.part data30_7 2622 1446) (Block.part data30_8 0 2283))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_7 2622 1446 (by decide +kernel)) (Block.ok.part holds30_8 0 2283 (by decide +kernel)))

theorem holds29_8 : Block.ok 18 data29_8 :=
  Block.pass (b := (Block.add (Block.part data30_6 2945 1122) (Block.part data30_7 0 2622))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_6 2945 1122 (by decide +kernel)) (Block.ok.part holds30_7 0 2622 (by decide +kernel)))

theorem holds29_7 : Block.ok 18 data29_7 :=
  Block.pass (b := (Block.add (Block.part data30_5 3236 832) (Block.part data30_6 0 2945))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_5 3236 832 (by decide +kernel)) (Block.ok.part holds30_6 0 2945 (by decide +kernel)))

theorem holds29_6 : Block.ok 18 data29_6 :=
  Block.pass (b := (Block.add (Block.part data30_4 3602 465) (Block.part data30_5 0 3236))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_4 3602 465 (by decide +kernel)) (Block.ok.part holds30_5 0 3236 (by decide +kernel)))

theorem holds29_5 : Block.ok 18 data29_5 :=
  Block.pass (b := (Block.add (Block.part data30_3 4042 26) (Block.part data30_4 0 3602))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_3 4042 26 (by decide +kernel)) (Block.ok.part holds30_4 0 3602 (by decide +kernel)))

theorem holds29_4 : Block.ok 18 data29_4 :=
  Block.pass (b := (Block.part data30_3 363 3679)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_3 363 3679 (by decide +kernel))

theorem holds29_3 : Block.ok 18 data29_3 :=
  Block.pass (b := (Block.add (Block.part data30_2 991 3076) (Block.part data30_3 0 363))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_2 991 3076 (by decide +kernel)) (Block.ok.part holds30_3 0 363 (by decide +kernel)))

theorem holds29_2 : Block.ok 18 data29_2 :=
  Block.pass (b := (Block.add (Block.part data30_1 1804 2264) (Block.part data30_2 0 991))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_1 1804 2264 (by decide +kernel)) (Block.ok.part holds30_2 0 991 (by decide +kernel)))

theorem holds29_1 : Block.ok 18 data29_1 :=
  Block.pass (b := (Block.add (Block.part data30_0 2630 1437) (Block.part data30_1 0 1804))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_0 2630 1437 (by decide +kernel)) (Block.ok.part holds30_1 0 1804 (by decide +kernel)))

theorem holds29_0 : Block.ok 18 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 2630)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 2630 (by decide +kernel))

theorem holds28_30 : Block.ok 18 data28_30 :=
  Block.pass (b := (Block.part data29_31 225 3819)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_31 225 3819 (by decide +kernel))

theorem holds28_29 : Block.ok 18 data28_29 :=
  Block.pass (b := (Block.add (Block.part data29_30 256 3787) (Block.part data29_31 0 225))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_30 256 3787 (by decide +kernel)) (Block.ok.part holds29_31 0 225 (by decide +kernel)))

theorem holds28_28 : Block.ok 18 data28_28 :=
  Block.pass (b := (Block.add (Block.part data29_29 140 3903) (Block.part data29_30 0 256))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_29 140 3903 (by decide +kernel)) (Block.ok.part holds29_30 0 256 (by decide +kernel)))

theorem holds28_27 : Block.ok 18 data28_27 :=
  Block.pass (b := (Block.add (Block.part data29_28 1 4042) (Block.part data29_29 0 140))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_28 1 4042 (by decide +kernel)) (Block.ok.part holds29_29 0 140 (by decide +kernel)))

theorem holds28_26 : Block.ok 18 data28_26 :=
  Block.pass (b := (Block.add (Block.part data29_26 3875 168) (Block.add data29_27 (Block.part data29_28 0 1)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_26 3875 168 (by decide +kernel)) (Block.ok.add holds29_27 (Block.ok.part holds29_28 0 1 (by decide +kernel))))

theorem holds28_25 : Block.ok 18 data28_25 :=
  Block.pass (b := (Block.add (Block.part data29_25 3722 321) (Block.part data29_26 0 3875))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_25 3722 321 (by decide +kernel)) (Block.ok.part holds29_26 0 3875 (by decide +kernel)))

theorem holds28_24 : Block.ok 18 data28_24 :=
  Block.pass (b := (Block.add (Block.part data29_24 3379 664) (Block.part data29_25 0 3722))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_24 3379 664 (by decide +kernel)) (Block.ok.part holds29_25 0 3722 (by decide +kernel)))

theorem holds28_23 : Block.ok 18 data28_23 :=
  Block.pass (b := (Block.add (Block.part data29_23 3033 1010) (Block.part data29_24 0 3379))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_23 3033 1010 (by decide +kernel)) (Block.ok.part holds29_24 0 3379 (by decide +kernel)))

theorem holds28_22 : Block.ok 18 data28_22 :=
  Block.pass (b := (Block.add (Block.part data29_22 2655 1389) (Block.part data29_23 0 3033))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_22 2655 1389 (by decide +kernel)) (Block.ok.part holds29_23 0 3033 (by decide +kernel)))
