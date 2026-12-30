module

public import PeakReview.Proofs.Press22.Part00086

/-! Terminal root 22. The kernel checks every transition on 145,892 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds29_51 : Block.ok 22 data29_51 :=
  Block.pass (b := (Block.add (Block.part data30_49 2996 1045) (Block.part data30_50 0 2495))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_49 2996 1045 (by decide +kernel)) (Block.ok.part holds30_50 0 2495 (by decide +kernel)))

theorem holds29_50 : Block.ok 22 data29_50 :=
  Block.pass (b := (Block.add (Block.part data30_48 3517 524) (Block.part data30_49 0 2996))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_48 3517 524 (by decide +kernel)) (Block.ok.part holds30_49 0 2996 (by decide +kernel)))

theorem holds29_49 : Block.ok 22 data29_49 :=
  Block.pass (b := (Block.part data30_48 119 3398)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_48 119 3398 (by decide +kernel))

theorem holds29_48 : Block.ok 22 data29_48 :=
  Block.pass (b := (Block.add (Block.part data30_47 718 3324) (Block.part data30_48 0 119))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_47 718 3324 (by decide +kernel)) (Block.ok.part holds30_48 0 119 (by decide +kernel)))

theorem holds29_47 : Block.ok 22 data29_47 :=
  Block.pass (b := (Block.add (Block.part data30_46 1206 2835) (Block.part data30_47 0 718))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_46 1206 2835 (by decide +kernel)) (Block.ok.part holds30_47 0 718 (by decide +kernel)))

theorem holds29_46 : Block.ok 22 data29_46 :=
  Block.pass (b := (Block.add (Block.part data30_45 1517 2524) (Block.part data30_46 0 1206))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_45 1517 2524 (by decide +kernel)) (Block.ok.part holds30_46 0 1206 (by decide +kernel)))

theorem holds29_45 : Block.ok 22 data29_45 :=
  Block.pass (b := (Block.add (Block.part data30_44 2146 1896) (Block.part data30_45 0 1517))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_44 2146 1896 (by decide +kernel)) (Block.ok.part holds30_45 0 1517 (by decide +kernel)))

theorem holds29_44 : Block.ok 22 data29_44 :=
  Block.pass (b := (Block.add (Block.part data30_43 2570 1471) (Block.part data30_44 0 2146))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_43 2570 1471 (by decide +kernel)) (Block.ok.part holds30_44 0 2146 (by decide +kernel)))

theorem holds29_43 : Block.ok 22 data29_43 :=
  Block.pass (b := (Block.add (Block.part data30_42 3017 1024) (Block.part data30_43 0 2570))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_42 3017 1024 (by decide +kernel)) (Block.ok.part holds30_43 0 2570 (by decide +kernel)))

theorem holds29_42 : Block.ok 22 data29_42 :=
  Block.pass (b := (Block.add (Block.part data30_41 3439 603) (Block.part data30_42 0 3017))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_41 3439 603 (by decide +kernel)) (Block.ok.part holds30_42 0 3017 (by decide +kernel)))

theorem holds29_41 : Block.ok 22 data29_41 :=
  Block.pass (b := (Block.add (Block.part data30_40 3772 269) (Block.part data30_41 0 3439))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_40 3772 269 (by decide +kernel)) (Block.ok.part holds30_41 0 3439 (by decide +kernel)))

theorem holds29_40 : Block.ok 22 data29_40 :=
  Block.pass (b := (Block.add (Block.part data30_39 4040 2) (Block.part data30_40 0 3772))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_39 4040 2 (by decide +kernel)) (Block.ok.part holds30_40 0 3772 (by decide +kernel)))

theorem holds29_39 : Block.ok 22 data29_39 :=
  Block.pass (b := (Block.part data30_39 386 3654)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_39 386 3654 (by decide +kernel))

theorem holds29_38 : Block.ok 22 data29_38 :=
  Block.pass (b := (Block.add (Block.part data30_38 861 3180) (Block.part data30_39 0 386))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_38 861 3180 (by decide +kernel)) (Block.ok.part holds30_39 0 386 (by decide +kernel)))

theorem holds29_37 : Block.ok 22 data29_37 :=
  Block.pass (b := (Block.add (Block.part data30_37 1279 2762) (Block.part data30_38 0 861))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_37 1279 2762 (by decide +kernel)) (Block.ok.part holds30_38 0 861 (by decide +kernel)))

theorem holds29_36 : Block.ok 22 data29_36 :=
  Block.pass (b := (Block.add (Block.part data30_36 1371 2671) (Block.part data30_37 0 1279))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_36 1371 2671 (by decide +kernel)) (Block.ok.part holds30_37 0 1279 (by decide +kernel)))

theorem holds29_35 : Block.ok 22 data29_35 :=
  Block.pass (b := (Block.add (Block.part data30_35 1492 2549) (Block.part data30_36 0 1371))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_35 1492 2549 (by decide +kernel)) (Block.ok.part holds30_36 0 1371 (by decide +kernel)))

theorem holds29_34 : Block.ok 22 data29_34 :=
  Block.pass (b := (Block.add (Block.part data30_34 1518 2523) (Block.part data30_35 0 1492))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_34 1518 2523 (by decide +kernel)) (Block.ok.part holds30_35 0 1492 (by decide +kernel)))

theorem holds29_33 : Block.ok 22 data29_33 :=
  Block.pass (b := (Block.add (Block.part data30_33 1455 2587) (Block.part data30_34 0 1518))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_33 1455 2587 (by decide +kernel)) (Block.ok.part holds30_34 0 1518 (by decide +kernel)))

theorem holds29_32 : Block.ok 22 data29_32 :=
  Block.pass (b := (Block.add (Block.part data30_32 1407 2634) (Block.part data30_33 0 1455))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_32 1407 2634 (by decide +kernel)) (Block.ok.part holds30_33 0 1455 (by decide +kernel)))

theorem holds29_31 : Block.ok 22 data29_31 :=
  Block.pass (b := (Block.add (Block.part data30_31 1298 2743) (Block.part data30_32 0 1407))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_31 1298 2743 (by decide +kernel)) (Block.ok.part holds30_32 0 1407 (by decide +kernel)))

theorem holds29_30 : Block.ok 22 data29_30 :=
  Block.pass (b := (Block.add (Block.part data30_30 1196 2846) (Block.part data30_31 0 1298))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_30 1196 2846 (by decide +kernel)) (Block.ok.part holds30_31 0 1298 (by decide +kernel)))

theorem holds29_29 : Block.ok 22 data29_29 :=
  Block.pass (b := (Block.add (Block.part data30_29 1089 2952) (Block.part data30_30 0 1196))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_29 1089 2952 (by decide +kernel)) (Block.ok.part holds30_30 0 1196 (by decide +kernel)))

theorem holds29_28 : Block.ok 22 data29_28 :=
  Block.pass (b := (Block.add (Block.part data30_28 856 3185) (Block.part data30_29 0 1089))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_28 856 3185 (by decide +kernel)) (Block.ok.part holds30_29 0 1089 (by decide +kernel)))

theorem holds29_27 : Block.ok 22 data29_27 :=
  Block.pass (b := (Block.add (Block.part data30_27 708 3334) (Block.part data30_28 0 856))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_27 708 3334 (by decide +kernel)) (Block.ok.part holds30_28 0 856 (by decide +kernel)))

theorem holds29_26 : Block.ok 22 data29_26 :=
  Block.pass (b := (Block.add (Block.part data30_26 613 3428) (Block.part data30_27 0 708))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_26 613 3428 (by decide +kernel)) (Block.ok.part holds30_27 0 708 (by decide +kernel)))

theorem holds29_25 : Block.ok 22 data29_25 :=
  Block.pass (b := (Block.add (Block.part data30_25 467 3575) (Block.part data30_26 0 613))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_25 467 3575 (by decide +kernel)) (Block.ok.part holds30_26 0 613 (by decide +kernel)))

theorem holds29_24 : Block.ok 22 data29_24 :=
  Block.pass (b := (Block.add (Block.part data30_24 393 3648) (Block.part data30_25 0 467))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_24 393 3648 (by decide +kernel)) (Block.ok.part holds30_25 0 467 (by decide +kernel)))

theorem holds29_23 : Block.ok 22 data29_23 :=
  Block.pass (b := (Block.add (Block.part data30_23 283 3758) (Block.part data30_24 0 393))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_23 283 3758 (by decide +kernel)) (Block.ok.part holds30_24 0 393 (by decide +kernel)))

theorem holds29_22 : Block.ok 22 data29_22 :=
  Block.pass (b := (Block.add (Block.part data30_22 165 3877) (Block.part data30_23 0 283))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_22 165 3877 (by decide +kernel)) (Block.ok.part holds30_23 0 283 (by decide +kernel)))

theorem holds29_21 : Block.ok 22 data29_21 :=
  Block.pass (b := (Block.add (Block.part data30_20 4023 18) (Block.add data30_21 (Block.part data30_22 0 165)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_20 4023 18 (by decide +kernel)) (Block.ok.add holds30_21 (Block.ok.part holds30_22 0 165 (by decide +kernel))))

theorem holds29_20 : Block.ok 22 data29_20 :=
  Block.pass (b := (Block.add (Block.part data30_19 3965 77) (Block.part data30_20 0 4023))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_19 3965 77 (by decide +kernel)) (Block.ok.part holds30_20 0 4023 (by decide +kernel)))

theorem holds29_19 : Block.ok 22 data29_19 :=
  Block.pass (b := (Block.add (Block.part data30_18 3615 426) (Block.part data30_19 0 3965))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_18 3615 426 (by decide +kernel)) (Block.ok.part holds30_19 0 3965 (by decide +kernel)))

theorem holds29_18 : Block.ok 22 data29_18 :=
  Block.pass (b := (Block.add (Block.part data30_17 3353 688) (Block.part data30_18 0 3615))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_17 3353 688 (by decide +kernel)) (Block.ok.part holds30_18 0 3615 (by decide +kernel)))

theorem holds29_17 : Block.ok 22 data29_17 :=
  Block.pass (b := (Block.add (Block.part data30_16 3287 755) (Block.part data30_17 0 3353))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_16 3287 755 (by decide +kernel)) (Block.ok.part holds30_17 0 3353 (by decide +kernel)))

theorem holds29_16 : Block.ok 22 data29_16 :=
  Block.pass (b := (Block.add (Block.part data30_15 3227 814) (Block.part data30_16 0 3287))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_15 3227 814 (by decide +kernel)) (Block.ok.part holds30_16 0 3287 (by decide +kernel)))
