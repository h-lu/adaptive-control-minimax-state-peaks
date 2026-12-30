module

public import PeakReview.Proofs.Edge16S021.Part00041

/-! Terminal root 16. The kernel checks every transition on 166,368 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S021
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.part data21_49 347 3633)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_49 347 3633 (by decide +kernel))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_48 476 3503) (Block.part data21_49 0 347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 476 3503 (by decide +kernel)) (Block.ok.part holds21_49 0 347 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_47 641 3338) (Block.part data21_48 0 476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 641 3338 (by decide +kernel)) (Block.ok.part holds21_48 0 476 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_46 822 3157) (Block.part data21_47 0 641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 822 3157 (by decide +kernel)) (Block.ok.part holds21_47 0 641 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_45 1132 2847) (Block.part data21_46 0 822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 1132 2847 (by decide +kernel)) (Block.ok.part holds21_46 0 822 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_44 1450 2529) (Block.part data21_45 0 1132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 1450 2529 (by decide +kernel)) (Block.ok.part holds21_45 0 1132 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_43 1589 2390) (Block.part data21_44 0 1450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 1589 2390 (by decide +kernel)) (Block.ok.part holds21_44 0 1450 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_42 1602 2377) (Block.part data21_43 0 1589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 1602 2377 (by decide +kernel)) (Block.ok.part holds21_43 0 1589 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_41 1590 2389) (Block.part data21_42 0 1602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 1590 2389 (by decide +kernel)) (Block.ok.part holds21_42 0 1602 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_40 1505 2474) (Block.part data21_41 0 1590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 1505 2474 (by decide +kernel)) (Block.ok.part holds21_41 0 1590 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_39 1491 2488) (Block.part data21_40 0 1505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 1491 2488 (by decide +kernel)) (Block.ok.part holds21_40 0 1505 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_38 1497 2482) (Block.part data21_39 0 1491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 1497 2482 (by decide +kernel)) (Block.ok.part holds21_39 0 1491 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_37 1624 2355) (Block.part data21_38 0 1497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 1624 2355 (by decide +kernel)) (Block.ok.part holds21_38 0 1497 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_36 1673 2306) (Block.part data21_37 0 1624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 1673 2306 (by decide +kernel)) (Block.ok.part holds21_37 0 1624 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_35 1612 2367) (Block.part data21_36 0 1673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 1612 2367 (by decide +kernel)) (Block.ok.part holds21_36 0 1673 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_34 1436 2543) (Block.part data21_35 0 1612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 1436 2543 (by decide +kernel)) (Block.ok.part holds21_35 0 1612 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_33 1122 2857) (Block.part data21_34 0 1436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 1122 2857 (by decide +kernel)) (Block.ok.part holds21_34 0 1436 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_32 932 3047) (Block.part data21_33 0 1122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 932 3047 (by decide +kernel)) (Block.ok.part holds21_33 0 1122 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_31 873 3106) (Block.part data21_32 0 932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 873 3106 (by decide +kernel)) (Block.ok.part holds21_32 0 932 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_30 914 3065) (Block.part data21_31 0 873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 914 3065 (by decide +kernel)) (Block.ok.part holds21_31 0 873 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_29 975 3004) (Block.part data21_30 0 914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 975 3004 (by decide +kernel)) (Block.ok.part holds21_30 0 914 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_28 987 2992) (Block.part data21_29 0 975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 987 2992 (by decide +kernel)) (Block.ok.part holds21_29 0 975 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_27 938 3041) (Block.part data21_28 0 987))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 938 3041 (by decide +kernel)) (Block.ok.part holds21_28 0 987 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_26 973 3006) (Block.part data21_27 0 938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 973 3006 (by decide +kernel)) (Block.ok.part holds21_27 0 938 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_25 911 3068) (Block.part data21_26 0 973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 911 3068 (by decide +kernel)) (Block.ok.part holds21_26 0 973 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_24 782 3198) (Block.part data21_25 0 911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 782 3198 (by decide +kernel)) (Block.ok.part holds21_25 0 911 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_23 770 3209) (Block.part data21_24 0 782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 770 3209 (by decide +kernel)) (Block.ok.part holds21_24 0 782 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_22 711 3268) (Block.part data21_23 0 770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 711 3268 (by decide +kernel)) (Block.ok.part holds21_23 0 770 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_21 676 3303) (Block.part data21_22 0 711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 676 3303 (by decide +kernel)) (Block.ok.part holds21_22 0 711 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_20 581 3398) (Block.part data21_21 0 676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 581 3398 (by decide +kernel)) (Block.ok.part holds21_21 0 676 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_19 367 3612) (Block.part data21_20 0 581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 367 3612 (by decide +kernel)) (Block.ok.part holds21_20 0 581 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_18 235 3744) (Block.part data21_19 0 367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 235 3744 (by decide +kernel)) (Block.ok.part holds21_19 0 367 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_17 162 3817) (Block.part data21_18 0 235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 162 3817 (by decide +kernel)) (Block.ok.part holds21_18 0 235 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_16 169 3810) (Block.part data21_17 0 162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 169 3810 (by decide +kernel)) (Block.ok.part holds21_17 0 162 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_15 277 3702) (Block.part data21_16 0 169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 277 3702 (by decide +kernel)) (Block.ok.part holds21_16 0 169 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_14 333 3646) (Block.part data21_15 0 277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 333 3646 (by decide +kernel)) (Block.ok.part holds21_15 0 277 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_13 438 3541) (Block.part data21_14 0 333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 438 3541 (by decide +kernel)) (Block.ok.part holds21_14 0 333 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_12 477 3502) (Block.part data21_13 0 438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 477 3502 (by decide +kernel)) (Block.ok.part holds21_13 0 438 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_11 455 3524) (Block.part data21_12 0 477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 455 3524 (by decide +kernel)) (Block.ok.part holds21_12 0 477 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_10 265 3714) (Block.part data21_11 0 455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 265 3714 (by decide +kernel)) (Block.ok.part holds21_11 0 455 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_9 183 3796) (Block.part data21_10 0 265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 183 3796 (by decide +kernel)) (Block.ok.part holds21_10 0 265 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_8 182 3797) (Block.part data21_9 0 183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 182 3797 (by decide +kernel)) (Block.ok.part holds21_9 0 183 (by decide +kernel)))
