module

public import PeakReview.Proofs.Press12.Part00066

/-! Terminal root 12. The kernel checks every transition on 147,344 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds38_46 : Block.ok 12 data38_46 :=
  Block.pass (b := (Block.part data39_38 517 3075)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_38 517 3075 (by decide +kernel))

theorem holds38_45 : Block.ok 12 data38_45 :=
  Block.pass (b := (Block.add (Block.part data39_37 1504 2582) (Block.part data39_38 0 517))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_37 1504 2582 (by decide +kernel)) (Block.ok.part holds39_38 0 517 (by decide +kernel)))

theorem holds38_44 : Block.ok 12 data38_44 :=
  Block.pass (b := (Block.add (Block.part data39_36 2388 1698) (Block.part data39_37 0 1504))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_36 2388 1698 (by decide +kernel)) (Block.ok.part holds39_37 0 1504 (by decide +kernel)))

theorem holds38_43 : Block.ok 12 data38_43 :=
  Block.pass (b := (Block.add (Block.part data39_35 3077 1008) (Block.part data39_36 0 2388))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_35 3077 1008 (by decide +kernel)) (Block.ok.part holds39_36 0 2388 (by decide +kernel)))

theorem holds38_42 : Block.ok 12 data38_42 :=
  Block.pass (b := (Block.add (Block.part data39_34 3578 508) (Block.part data39_35 0 3077))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_34 3578 508 (by decide +kernel)) (Block.ok.part holds39_35 0 3077 (by decide +kernel)))

theorem holds38_41 : Block.ok 12 data38_41 :=
  Block.pass (b := (Block.add (Block.part data39_33 3981 105) (Block.part data39_34 0 3578))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_33 3981 105 (by decide +kernel)) (Block.ok.part holds39_34 0 3578 (by decide +kernel)))

theorem holds38_40 : Block.ok 12 data38_40 :=
  Block.pass (b := (Block.part data39_33 527 3454)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_33 527 3454 (by decide +kernel))

theorem holds38_39 : Block.ok 12 data38_39 :=
  Block.pass (b := (Block.add (Block.part data39_32 1372 2713) (Block.part data39_33 0 527))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_32 1372 2713 (by decide +kernel)) (Block.ok.part holds39_33 0 527 (by decide +kernel)))

theorem holds38_38 : Block.ok 12 data38_38 :=
  Block.pass (b := (Block.add (Block.part data39_31 2382 1704) (Block.part data39_32 0 1372))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_31 2382 1704 (by decide +kernel)) (Block.ok.part holds39_32 0 1372 (by decide +kernel)))

theorem holds38_37 : Block.ok 12 data38_37 :=
  Block.pass (b := (Block.add (Block.part data39_30 3450 636) (Block.part data39_31 0 2382))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_30 3450 636 (by decide +kernel)) (Block.ok.part holds39_31 0 2382 (by decide +kernel)))

theorem holds38_36 : Block.ok 12 data38_36 :=
  Block.pass (b := (Block.part data39_30 418 3032)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_30 418 3032 (by decide +kernel))

theorem holds38_35 : Block.ok 12 data38_35 :=
  Block.pass (b := (Block.add (Block.part data39_29 1491 2594) (Block.part data39_30 0 418))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_29 1491 2594 (by decide +kernel)) (Block.ok.part holds39_30 0 418 (by decide +kernel)))

theorem holds38_34 : Block.ok 12 data38_34 :=
  Block.pass (b := (Block.add (Block.part data39_28 2545 1541) (Block.part data39_29 0 1491))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_28 2545 1541 (by decide +kernel)) (Block.ok.part holds39_29 0 1491 (by decide +kernel)))

theorem holds38_33 : Block.ok 12 data38_33 :=
  Block.pass (b := (Block.add (Block.part data39_27 3596 489) (Block.part data39_28 0 2545))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_27 3596 489 (by decide +kernel)) (Block.ok.part holds39_28 0 2545 (by decide +kernel)))

theorem holds38_32 : Block.ok 12 data38_32 :=
  Block.pass (b := (Block.part data39_27 456 3140)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_27 456 3140 (by decide +kernel))

theorem holds38_31 : Block.ok 12 data38_31 :=
  Block.pass (b := (Block.add (Block.part data39_26 1454 2632) (Block.part data39_27 0 456))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_26 1454 2632 (by decide +kernel)) (Block.ok.part holds39_27 0 456 (by decide +kernel)))

theorem holds38_30 : Block.ok 12 data38_30 :=
  Block.pass (b := (Block.add (Block.part data39_25 2389 1697) (Block.part data39_26 0 1454))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_25 2389 1697 (by decide +kernel)) (Block.ok.part holds39_26 0 1454 (by decide +kernel)))

theorem holds38_29 : Block.ok 12 data38_29 :=
  Block.pass (b := (Block.add (Block.part data39_24 3304 781) (Block.part data39_25 0 2389))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_24 3304 781 (by decide +kernel)) (Block.ok.part holds39_25 0 2389 (by decide +kernel)))

theorem holds38_28 : Block.ok 12 data38_28 :=
  Block.pass (b := (Block.add (Block.part data39_23 4077 9) (Block.part data39_24 0 3304))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_23 4077 9 (by decide +kernel)) (Block.ok.part holds39_24 0 3304 (by decide +kernel)))

theorem holds38_27 : Block.ok 12 data38_27 :=
  Block.pass (b := (Block.part data39_23 639 3438)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_23 639 3438 (by decide +kernel))

theorem holds38_26 : Block.ok 12 data38_26 :=
  Block.pass (b := (Block.add (Block.part data39_22 834 3252) (Block.part data39_23 0 639))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_22 834 3252 (by decide +kernel)) (Block.ok.part holds39_23 0 639 (by decide +kernel)))

theorem holds38_25 : Block.ok 12 data38_25 :=
  Block.pass (b := (Block.add (Block.part data39_21 1168 2917) (Block.part data39_22 0 834))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_21 1168 2917 (by decide +kernel)) (Block.ok.part holds39_22 0 834 (by decide +kernel)))

theorem holds38_24 : Block.ok 12 data38_24 :=
  Block.pass (b := (Block.add (Block.part data39_20 1725 2361) (Block.part data39_21 0 1168))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_20 1725 2361 (by decide +kernel)) (Block.ok.part holds39_21 0 1168 (by decide +kernel)))

theorem holds38_23 : Block.ok 12 data38_23 :=
  Block.pass (b := (Block.add (Block.part data39_19 2306 1779) (Block.part data39_20 0 1725))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_19 2306 1779 (by decide +kernel)) (Block.ok.part holds39_20 0 1725 (by decide +kernel)))

theorem holds38_22 : Block.ok 12 data38_22 :=
  Block.pass (b := (Block.add (Block.part data39_18 2896 1190) (Block.part data39_19 0 2306))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_18 2896 1190 (by decide +kernel)) (Block.ok.part holds39_19 0 2306 (by decide +kernel)))

theorem holds38_21 : Block.ok 12 data38_21 :=
  Block.pass (b := (Block.add (Block.part data39_17 3551 535) (Block.part data39_18 0 2896))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_17 3551 535 (by decide +kernel)) (Block.ok.part holds39_18 0 2896 (by decide +kernel)))

theorem holds38_20 : Block.ok 12 data38_20 :=
  Block.pass (b := (Block.part data39_17 162 3389)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_17 162 3389 (by decide +kernel))

theorem holds38_19 : Block.ok 12 data38_19 :=
  Block.pass (b := (Block.add (Block.part data39_16 752 3333) (Block.part data39_17 0 162))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_16 752 3333 (by decide +kernel)) (Block.ok.part holds39_17 0 162 (by decide +kernel)))

theorem holds38_18 : Block.ok 12 data38_18 :=
  Block.pass (b := (Block.add (Block.part data39_15 1234 2852) (Block.part data39_16 0 752))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_15 1234 2852 (by decide +kernel)) (Block.ok.part holds39_16 0 752 (by decide +kernel)))

theorem holds38_17 : Block.ok 12 data38_17 :=
  Block.pass (b := (Block.add (Block.part data39_14 1881 2205) (Block.part data39_15 0 1234))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_14 1881 2205 (by decide +kernel)) (Block.ok.part holds39_15 0 1234 (by decide +kernel)))

theorem holds38_16 : Block.ok 12 data38_16 :=
  Block.pass (b := (Block.add (Block.part data39_13 2529 1556) (Block.part data39_14 0 1881))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_13 2529 1556 (by decide +kernel)) (Block.ok.part holds39_14 0 1881 (by decide +kernel)))

theorem holds38_15 : Block.ok 12 data38_15 :=
  Block.pass (b := (Block.add (Block.part data39_12 3156 930) (Block.part data39_13 0 2529))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_12 3156 930 (by decide +kernel)) (Block.ok.part holds39_13 0 2529 (by decide +kernel)))

theorem holds38_14 : Block.ok 12 data38_14 :=
  Block.pass (b := (Block.add (Block.part data39_11 3855 231) (Block.part data39_12 0 3156))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_11 3855 231 (by decide +kernel)) (Block.ok.part holds39_12 0 3156 (by decide +kernel)))

theorem holds38_13 : Block.ok 12 data38_13 :=
  Block.pass (b := (Block.part data39_11 524 3331)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_11 524 3331 (by decide +kernel))

theorem holds38_12 : Block.ok 12 data38_12 :=
  Block.pass (b := (Block.add (Block.part data39_10 1300 2785) (Block.part data39_11 0 524))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_10 1300 2785 (by decide +kernel)) (Block.ok.part holds39_11 0 524 (by decide +kernel)))

theorem holds38_11 : Block.ok 12 data38_11 :=
  Block.pass (b := (Block.add (Block.part data39_9 1937 2149) (Block.part data39_10 0 1300))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_9 1937 2149 (by decide +kernel)) (Block.ok.part holds39_10 0 1300 (by decide +kernel)))
