module

public import PeakReview.Proofs.Edge16S029.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,736 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_36 2938 1020) (Block.part data23_37 0 3056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_36 2938 1020 (by decide +kernel)) (Block.ok.part holds23_37 0 3056 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_35 2814 1145) (Block.part data23_36 0 2938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 2814 1145 (by decide +kernel)) (Block.ok.part holds23_36 0 2938 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_34 2631 1328) (Block.part data23_35 0 2814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 2631 1328 (by decide +kernel)) (Block.ok.part holds23_35 0 2814 (by decide +kernel)))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_33 2575 1383) (Block.part data23_34 0 2631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 2575 1383 (by decide +kernel)) (Block.ok.part holds23_34 0 2631 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_32 2548 1411) (Block.part data23_33 0 2575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 2548 1411 (by decide +kernel)) (Block.ok.part holds23_33 0 2575 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_31 2573 1385) (Block.part data23_32 0 2548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 2573 1385 (by decide +kernel)) (Block.ok.part holds23_32 0 2548 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_30 2535 1424) (Block.part data23_31 0 2573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 2535 1424 (by decide +kernel)) (Block.ok.part holds23_31 0 2573 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_29 2427 1532) (Block.part data23_30 0 2535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 2427 1532 (by decide +kernel)) (Block.ok.part holds23_30 0 2535 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_28 2315 1643) (Block.part data23_29 0 2427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 2315 1643 (by decide +kernel)) (Block.ok.part holds23_29 0 2427 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_27 2207 1752) (Block.part data23_28 0 2315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 2207 1752 (by decide +kernel)) (Block.ok.part holds23_28 0 2315 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_26 2180 1778) (Block.part data23_27 0 2207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 2180 1778 (by decide +kernel)) (Block.ok.part holds23_27 0 2207 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_25 2018 1941) (Block.part data23_26 0 2180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 2018 1941 (by decide +kernel)) (Block.ok.part holds23_26 0 2180 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_24 1715 2243) (Block.part data23_25 0 2018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 1715 2243 (by decide +kernel)) (Block.ok.part holds23_25 0 2018 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_23 1493 2466) (Block.part data23_24 0 1715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 1493 2466 (by decide +kernel)) (Block.ok.part holds23_24 0 1715 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_22 1182 2777) (Block.part data23_23 0 1493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 1182 2777 (by decide +kernel)) (Block.ok.part holds23_23 0 1493 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_21 963 2995) (Block.part data23_22 0 1182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 963 2995 (by decide +kernel)) (Block.ok.part holds23_22 0 1182 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_20 759 3200) (Block.part data23_21 0 963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 759 3200 (by decide +kernel)) (Block.ok.part holds23_21 0 963 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_19 639 3319) (Block.part data23_20 0 759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 639 3319 (by decide +kernel)) (Block.ok.part holds23_20 0 759 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_18 476 3483) (Block.part data23_19 0 639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 476 3483 (by decide +kernel)) (Block.ok.part holds23_19 0 639 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_17 371 3588) (Block.part data23_18 0 476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 371 3588 (by decide +kernel)) (Block.ok.part holds23_18 0 476 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_16 176 3782) (Block.part data23_17 0 371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 176 3782 (by decide +kernel)) (Block.ok.part holds23_17 0 371 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_14 3869 89) (Block.add data23_15 (Block.part data23_16 0 176)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 3869 89 (by decide +kernel)) (Block.ok.add holds23_15 (Block.ok.part holds23_16 0 176 (by decide +kernel))))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_13 3684 275) (Block.part data23_14 0 3869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 3684 275 (by decide +kernel)) (Block.ok.part holds23_14 0 3869 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_12 3649 309) (Block.part data23_13 0 3684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 3649 309 (by decide +kernel)) (Block.ok.part holds23_13 0 3684 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_11 3675 284) (Block.part data23_12 0 3649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 3675 284 (by decide +kernel)) (Block.ok.part holds23_12 0 3649 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_10 3816 143) (Block.part data23_11 0 3675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 3816 143 (by decide +kernel)) (Block.ok.part holds23_11 0 3675 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.part data23_10 36 3780)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_10 36 3780 (by decide +kernel))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_9 185 3773) (Block.part data23_10 0 36))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 185 3773 (by decide +kernel)) (Block.ok.part holds23_10 0 36 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_8 326 3633) (Block.part data23_9 0 185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 326 3633 (by decide +kernel)) (Block.ok.part holds23_9 0 185 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_7 573 3385) (Block.part data23_8 0 326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 573 3385 (by decide +kernel)) (Block.ok.part holds23_8 0 326 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 1020 2939) (Block.part data23_7 0 573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 1020 2939 (by decide +kernel)) (Block.ok.part holds23_7 0 573 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 1524 2435) (Block.part data23_6 0 1020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 1524 2435 (by decide +kernel)) (Block.ok.part holds23_6 0 1020 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 2011 1947) (Block.part data23_5 0 1524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 2011 1947 (by decide +kernel)) (Block.ok.part holds23_5 0 1524 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 2485 1474) (Block.part data23_4 0 2011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2485 1474 (by decide +kernel)) (Block.ok.part holds23_4 0 2011 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 3028 930) (Block.part data23_3 0 2485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3028 930 (by decide +kernel)) (Block.ok.part holds23_3 0 2485 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 3497 462) (Block.part data23_2 0 3028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3497 462 (by decide +kernel)) (Block.ok.part holds23_2 0 3028 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3827 131) (Block.part data23_1 0 3497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3827 131 (by decide +kernel)) (Block.ok.part holds23_1 0 3497 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3827)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3827 (by decide +kernel))

theorem holds21_62 : Block.ok 16 data21_62 :=
  Block.pass (b := (Block.part data22_53 1199 2823)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_53 1199 2823 (by decide +kernel))

theorem holds21_61 : Block.ok 16 data21_61 :=
  Block.pass (b := (Block.add (Block.part data22_52 2475 1547) (Block.part data22_53 0 1199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_52 2475 1547 (by decide +kernel)) (Block.ok.part holds22_53 0 1199 (by decide +kernel)))

theorem holds21_60 : Block.ok 16 data21_60 :=
  Block.pass (b := (Block.add (Block.part data22_51 3773 248) (Block.part data22_52 0 2475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_51 3773 248 (by decide +kernel)) (Block.ok.part holds22_52 0 2475 (by decide +kernel)))

theorem holds21_59 : Block.ok 16 data21_59 :=
  Block.pass (b := (Block.part data22_51 933 2840)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_51 933 2840 (by decide +kernel))
