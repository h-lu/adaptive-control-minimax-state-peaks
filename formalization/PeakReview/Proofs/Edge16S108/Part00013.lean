module

public import PeakReview.Proofs.Edge16S108.Part00006

/-! Terminal root 16. The kernel checks every transition on 165,703 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S108
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds27_15 : Block.ok 16 data27_15 :=
  Block.pass (b := (Block.add (Block.part data28_11 3572 454) (Block.part data28_12 0 2129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_11 3572 454 (by decide +kernel)) (Block.ok.part holds28_12 0 2129 (by decide +kernel)))

theorem holds27_14 : Block.ok 16 data27_14 :=
  Block.pass (b := (Block.part data28_11 518 3054)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_11 518 3054 (by decide +kernel))

theorem holds27_13 : Block.ok 16 data27_13 :=
  Block.pass (b := (Block.add (Block.part data28_10 1464 2562) (Block.part data28_11 0 518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_10 1464 2562 (by decide +kernel)) (Block.ok.part holds28_11 0 518 (by decide +kernel)))

theorem holds27_12 : Block.ok 16 data27_12 :=
  Block.pass (b := (Block.add (Block.part data28_9 2251 1776) (Block.part data28_10 0 1464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_9 2251 1776 (by decide +kernel)) (Block.ok.part holds28_10 0 1464 (by decide +kernel)))

theorem holds27_11 : Block.ok 16 data27_11 :=
  Block.pass (b := (Block.add (Block.part data28_8 3202 824) (Block.part data28_9 0 2251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_8 3202 824 (by decide +kernel)) (Block.ok.part holds28_9 0 2251 (by decide +kernel)))

theorem holds27_10 : Block.ok 16 data27_10 :=
  Block.pass (b := (Block.add (Block.part data28_7 3865 161) (Block.part data28_8 0 3202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_7 3865 161 (by decide +kernel)) (Block.ok.part holds28_8 0 3202 (by decide +kernel)))

theorem holds27_9 : Block.ok 16 data27_9 :=
  Block.pass (b := (Block.part data28_7 391 3474)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_7 391 3474 (by decide +kernel))

theorem holds27_8 : Block.ok 16 data27_8 :=
  Block.pass (b := (Block.add (Block.part data28_6 1123 2903) (Block.part data28_7 0 391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_6 1123 2903 (by decide +kernel)) (Block.ok.part holds28_7 0 391 (by decide +kernel)))

theorem holds27_7 : Block.ok 16 data27_7 :=
  Block.pass (b := (Block.add (Block.part data28_5 2178 1848) (Block.part data28_6 0 1123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_5 2178 1848 (by decide +kernel)) (Block.ok.part holds28_6 0 1123 (by decide +kernel)))

theorem holds27_6 : Block.ok 16 data27_6 :=
  Block.pass (b := (Block.add (Block.part data28_4 3334 693) (Block.part data28_5 0 2178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_4 3334 693 (by decide +kernel)) (Block.ok.part holds28_5 0 2178 (by decide +kernel)))

theorem holds27_5 : Block.ok 16 data27_5 :=
  Block.pass (b := (Block.part data28_4 109 3225)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_4 109 3225 (by decide +kernel))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.add (Block.part data28_3 946 3080) (Block.part data28_4 0 109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_3 946 3080 (by decide +kernel)) (Block.ok.part holds28_4 0 109 (by decide +kernel)))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_2 1689 2337) (Block.part data28_3 0 946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 1689 2337 (by decide +kernel)) (Block.ok.part holds28_3 0 946 (by decide +kernel)))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_1 2434 1592) (Block.part data28_2 0 1689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 2434 1592 (by decide +kernel)) (Block.ok.part holds28_2 0 1689 (by decide +kernel)))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_0 3154 872) (Block.part data28_1 0 2434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 3154 872 (by decide +kernel)) (Block.ok.part holds28_1 0 2434 (by decide +kernel)))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 3154)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 3154 (by decide +kernel))

theorem holds26_26 : Block.ok 16 data26_26 :=
  Block.pass (b := (Block.part data27_25 992 2984)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_25 992 2984 (by decide +kernel))

theorem holds26_25 : Block.ok 16 data26_25 :=
  Block.pass (b := (Block.add (Block.part data27_24 2446 1530) (Block.part data27_25 0 992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_24 2446 1530 (by decide +kernel)) (Block.ok.part holds27_25 0 992 (by decide +kernel)))

theorem holds26_24 : Block.ok 16 data26_24 :=
  Block.pass (b := (Block.add (Block.part data27_23 3422 554) (Block.part data27_24 0 2446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_23 3422 554 (by decide +kernel)) (Block.ok.part holds27_24 0 2446 (by decide +kernel)))

theorem holds26_23 : Block.ok 16 data26_23 :=
  Block.pass (b := (Block.part data27_23 208 3214)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_23 208 3214 (by decide +kernel))

theorem holds26_22 : Block.ok 16 data26_22 :=
  Block.pass (b := (Block.add (Block.part data27_22 451 3525) (Block.part data27_23 0 208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_22 451 3525 (by decide +kernel)) (Block.ok.part holds27_23 0 208 (by decide +kernel)))

theorem holds26_21 : Block.ok 16 data26_21 :=
  Block.pass (b := (Block.add (Block.part data27_21 391 3585) (Block.part data27_22 0 451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_21 391 3585 (by decide +kernel)) (Block.ok.part holds27_22 0 451 (by decide +kernel)))

theorem holds26_20 : Block.ok 16 data26_20 :=
  Block.pass (b := (Block.add (Block.part data27_20 230 3746) (Block.part data27_21 0 391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_20 230 3746 (by decide +kernel)) (Block.ok.part holds27_21 0 391 (by decide +kernel)))

theorem holds26_19 : Block.ok 16 data26_19 :=
  Block.pass (b := (Block.add (Block.part data27_19 53 3923) (Block.part data27_20 0 230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_19 53 3923 (by decide +kernel)) (Block.ok.part holds27_20 0 230 (by decide +kernel)))

theorem holds26_18 : Block.ok 16 data26_18 :=
  Block.pass (b := (Block.add (Block.part data27_17 3903 72) (Block.add data27_18 (Block.part data27_19 0 53)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_17 3903 72 (by decide +kernel)) (Block.ok.add holds27_18 (Block.ok.part holds27_19 0 53 (by decide +kernel))))

theorem holds26_17 : Block.ok 16 data26_17 :=
  Block.pass (b := (Block.add (Block.part data27_16 3796 180) (Block.part data27_17 0 3903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_16 3796 180 (by decide +kernel)) (Block.ok.part holds27_17 0 3903 (by decide +kernel)))

theorem holds26_16 : Block.ok 16 data26_16 :=
  Block.pass (b := (Block.add (Block.part data27_15 3862 114) (Block.part data27_16 0 3796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_15 3862 114 (by decide +kernel)) (Block.ok.part holds27_16 0 3796 (by decide +kernel)))

theorem holds26_15 : Block.ok 16 data26_15 :=
  Block.pass (b := (Block.part data27_15 127 3735)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_15 127 3735 (by decide +kernel))

theorem holds26_14 : Block.ok 16 data26_14 :=
  Block.pass (b := (Block.add (Block.part data27_14 378 3598) (Block.part data27_15 0 127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_14 378 3598 (by decide +kernel)) (Block.ok.part holds27_15 0 127 (by decide +kernel)))

theorem holds26_13 : Block.ok 16 data26_13 :=
  Block.pass (b := (Block.add (Block.part data27_13 540 3436) (Block.part data27_14 0 378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_13 540 3436 (by decide +kernel)) (Block.ok.part holds27_14 0 378 (by decide +kernel)))

theorem holds26_12 : Block.ok 16 data26_12 :=
  Block.pass (b := (Block.add (Block.part data27_12 689 3287) (Block.part data27_13 0 540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_12 689 3287 (by decide +kernel)) (Block.ok.part holds27_13 0 540 (by decide +kernel)))

theorem holds26_11 : Block.ok 16 data26_11 :=
  Block.pass (b := (Block.add (Block.part data27_11 795 3181) (Block.part data27_12 0 689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_11 795 3181 (by decide +kernel)) (Block.ok.part holds27_12 0 689 (by decide +kernel)))

theorem holds26_10 : Block.ok 16 data26_10 :=
  Block.pass (b := (Block.add (Block.part data27_10 759 3217) (Block.part data27_11 0 795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_10 759 3217 (by decide +kernel)) (Block.ok.part holds27_11 0 795 (by decide +kernel)))

theorem holds26_9 : Block.ok 16 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_9 612 3364) (Block.part data27_10 0 759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_9 612 3364 (by decide +kernel)) (Block.ok.part holds27_10 0 759 (by decide +kernel)))

theorem holds26_8 : Block.ok 16 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_8 494 3481) (Block.part data27_9 0 612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 494 3481 (by decide +kernel)) (Block.ok.part holds27_9 0 612 (by decide +kernel)))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_7 596 3380) (Block.part data27_8 0 494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 596 3380 (by decide +kernel)) (Block.ok.part holds27_8 0 494 (by decide +kernel)))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_6 762 3214) (Block.part data27_7 0 596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_6 762 3214 (by decide +kernel)) (Block.ok.part holds27_7 0 596 (by decide +kernel)))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_5 675 3301) (Block.part data27_6 0 762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 675 3301 (by decide +kernel)) (Block.ok.part holds27_6 0 762 (by decide +kernel)))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_4 538 3438) (Block.part data27_5 0 675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 538 3438 (by decide +kernel)) (Block.ok.part holds27_5 0 675 (by decide +kernel)))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_3 354 3622) (Block.part data27_4 0 538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 354 3622 (by decide +kernel)) (Block.ok.part holds27_4 0 538 (by decide +kernel)))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_2 153 3823) (Block.part data27_3 0 354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 153 3823 (by decide +kernel)) (Block.ok.part holds27_3 0 354 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add data27_1 (Block.part data27_2 0 153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds27_1 (Block.ok.part holds27_2 0 153 (by decide +kernel)))
