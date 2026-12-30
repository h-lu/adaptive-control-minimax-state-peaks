module

public import PeakReview.Proofs.Edge20S016.Part00013

/-! Terminal root 20. The kernel checks every transition on 168,511 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_53 : Block.ok 20 data18_53 :=
  Block.pass (b := (Block.add (Block.part data19_50 2014 1960) (Block.part data19_51 0 1793))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 2014 1960 (by decide +kernel)) (Block.ok.part holds19_51 0 1793 (by decide +kernel)))

theorem holds18_52 : Block.ok 20 data18_52 :=
  Block.pass (b := (Block.add (Block.part data19_49 2256 1718) (Block.part data19_50 0 2014))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 2256 1718 (by decide +kernel)) (Block.ok.part holds19_50 0 2014 (by decide +kernel)))

theorem holds18_51 : Block.ok 20 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_48 2599 1375) (Block.part data19_49 0 2256))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 2599 1375 (by decide +kernel)) (Block.ok.part holds19_49 0 2256 (by decide +kernel)))

theorem holds18_50 : Block.ok 20 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_47 2841 1133) (Block.part data19_48 0 2599))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 2841 1133 (by decide +kernel)) (Block.ok.part holds19_48 0 2599 (by decide +kernel)))

theorem holds18_49 : Block.ok 20 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_46 3187 787) (Block.part data19_47 0 2841))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 3187 787 (by decide +kernel)) (Block.ok.part holds19_47 0 2841 (by decide +kernel)))

theorem holds18_48 : Block.ok 20 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_45 3621 353) (Block.part data19_46 0 3187))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 3621 353 (by decide +kernel)) (Block.ok.part holds19_46 0 3187 (by decide +kernel)))

theorem holds18_47 : Block.ok 20 data18_47 :=
  Block.pass (b := (Block.part data19_45 128 3493)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_45 128 3493 (by decide +kernel))

theorem holds18_46 : Block.ok 20 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_44 640 3334) (Block.part data19_45 0 128))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 640 3334 (by decide +kernel)) (Block.ok.part holds19_45 0 128 (by decide +kernel)))

theorem holds18_45 : Block.ok 20 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_43 1208 2766) (Block.part data19_44 0 640))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 1208 2766 (by decide +kernel)) (Block.ok.part holds19_44 0 640 (by decide +kernel)))

theorem holds18_44 : Block.ok 20 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_42 1787 2187) (Block.part data19_43 0 1208))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 1787 2187 (by decide +kernel)) (Block.ok.part holds19_43 0 1208 (by decide +kernel)))

theorem holds18_43 : Block.ok 20 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_41 2595 1379) (Block.part data19_42 0 1787))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 2595 1379 (by decide +kernel)) (Block.ok.part holds19_42 0 1787 (by decide +kernel)))

theorem holds18_42 : Block.ok 20 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_40 3042 932) (Block.part data19_41 0 2595))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 3042 932 (by decide +kernel)) (Block.ok.part holds19_41 0 2595 (by decide +kernel)))

theorem holds18_41 : Block.ok 20 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_39 3527 447) (Block.part data19_40 0 3042))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 3527 447 (by decide +kernel)) (Block.ok.part holds19_40 0 3042 (by decide +kernel)))

theorem holds18_40 : Block.ok 20 data18_40 :=
  Block.pass (b := (Block.part data19_39 195 3332)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_39 195 3332 (by decide +kernel))

theorem holds18_39 : Block.ok 20 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_38 739 3235) (Block.part data19_39 0 195))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 739 3235 (by decide +kernel)) (Block.ok.part holds19_39 0 195 (by decide +kernel)))

theorem holds18_38 : Block.ok 20 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_37 1393 2581) (Block.part data19_38 0 739))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 1393 2581 (by decide +kernel)) (Block.ok.part holds19_38 0 739 (by decide +kernel)))

theorem holds18_37 : Block.ok 20 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_36 2035 1939) (Block.part data19_37 0 1393))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 2035 1939 (by decide +kernel)) (Block.ok.part holds19_37 0 1393 (by decide +kernel)))

theorem holds18_36 : Block.ok 20 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_35 2468 1506) (Block.part data19_36 0 2035))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 2468 1506 (by decide +kernel)) (Block.ok.part holds19_36 0 2035 (by decide +kernel)))

theorem holds18_35 : Block.ok 20 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_34 2939 1035) (Block.part data19_35 0 2468))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 2939 1035 (by decide +kernel)) (Block.ok.part holds19_35 0 2468 (by decide +kernel)))

theorem holds18_34 : Block.ok 20 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_33 3318 656) (Block.part data19_34 0 2939))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 3318 656 (by decide +kernel)) (Block.ok.part holds19_34 0 2939 (by decide +kernel)))

theorem holds18_33 : Block.ok 20 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_32 3700 274) (Block.part data19_33 0 3318))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 3700 274 (by decide +kernel)) (Block.ok.part holds19_33 0 3318 (by decide +kernel)))

theorem holds18_32 : Block.ok 20 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_31 3966 8) (Block.part data19_32 0 3700))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 3966 8 (by decide +kernel)) (Block.ok.part holds19_32 0 3700 (by decide +kernel)))

theorem holds18_31 : Block.ok 20 data18_31 :=
  Block.pass (b := (Block.part data19_31 185 3781)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_31 185 3781 (by decide +kernel))

theorem holds18_30 : Block.ok 20 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_30 273 3701) (Block.part data19_31 0 185))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 273 3701 (by decide +kernel)) (Block.ok.part holds19_31 0 185 (by decide +kernel)))

theorem holds18_29 : Block.ok 20 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_29 281 3693) (Block.part data19_30 0 273))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 281 3693 (by decide +kernel)) (Block.ok.part holds19_30 0 273 (by decide +kernel)))

theorem holds18_28 : Block.ok 20 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_28 136 3838) (Block.part data19_29 0 281))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 136 3838 (by decide +kernel)) (Block.ok.part holds19_29 0 281 (by decide +kernel)))

theorem holds18_27 : Block.ok 20 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_26 3949 25) (Block.add data19_27 (Block.part data19_28 0 136)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 3949 25 (by decide +kernel)) (Block.ok.add holds19_27 (Block.ok.part holds19_28 0 136 (by decide +kernel))))

theorem holds18_26 : Block.ok 20 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_25 3790 184) (Block.part data19_26 0 3949))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3790 184 (by decide +kernel)) (Block.ok.part holds19_26 0 3949 (by decide +kernel)))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_24 3736 238) (Block.part data19_25 0 3790))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 3736 238 (by decide +kernel)) (Block.ok.part holds19_25 0 3790 (by decide +kernel)))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_23 3510 464) (Block.part data19_24 0 3736))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3510 464 (by decide +kernel)) (Block.ok.part holds19_24 0 3736 (by decide +kernel)))

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_22 3335 639) (Block.part data19_23 0 3510))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 3335 639 (by decide +kernel)) (Block.ok.part holds19_23 0 3510 (by decide +kernel)))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_21 3302 672) (Block.part data19_22 0 3335))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 3302 672 (by decide +kernel)) (Block.ok.part holds19_22 0 3335 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_20 3332 642) (Block.part data19_21 0 3302))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 3332 642 (by decide +kernel)) (Block.ok.part holds19_21 0 3302 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_19 3324 650) (Block.part data19_20 0 3332))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 3324 650 (by decide +kernel)) (Block.ok.part holds19_20 0 3332 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_18 3200 774) (Block.part data19_19 0 3324))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 3200 774 (by decide +kernel)) (Block.ok.part holds19_19 0 3324 (by decide +kernel)))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_17 3344 630) (Block.part data19_18 0 3200))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 3344 630 (by decide +kernel)) (Block.ok.part holds19_18 0 3200 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_16 3387 587) (Block.part data19_17 0 3344))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 3387 587 (by decide +kernel)) (Block.ok.part holds19_17 0 3344 (by decide +kernel)))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_15 3381 593) (Block.part data19_16 0 3387))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3381 593 (by decide +kernel)) (Block.ok.part holds19_16 0 3387 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_14 3410 564) (Block.part data19_15 0 3381))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 3410 564 (by decide +kernel)) (Block.ok.part holds19_15 0 3381 (by decide +kernel)))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_13 3392 582) (Block.part data19_14 0 3410))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 3392 582 (by decide +kernel)) (Block.ok.part holds19_14 0 3410 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_12 3369 605) (Block.part data19_13 0 3392))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 3369 605 (by decide +kernel)) (Block.ok.part holds19_13 0 3392 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_11 3212 762) (Block.part data19_12 0 3369))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 3212 762 (by decide +kernel)) (Block.ok.part holds19_12 0 3369 (by decide +kernel)))
