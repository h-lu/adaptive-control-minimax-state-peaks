module

public import PeakReview.Proofs.Edge16S099.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,588 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S099
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds27_13 : Block.ok 16 data27_13 :=
  Block.pass (b := (Block.add (Block.part data28_9 1758 2272) (Block.part data28_10 0 861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_9 1758 2272 (by decide +kernel)) (Block.ok.part holds28_10 0 861 (by decide +kernel)))

theorem holds27_12 : Block.ok 16 data27_12 :=
  Block.pass (b := (Block.add (Block.part data28_8 2934 1096) (Block.part data28_9 0 1758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_8 2934 1096 (by decide +kernel)) (Block.ok.part holds28_9 0 1758 (by decide +kernel)))

theorem holds27_11 : Block.ok 16 data27_11 :=
  Block.pass (b := (Block.part data28_8 341 2593)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_8 341 2593 (by decide +kernel))

theorem holds27_10 : Block.ok 16 data27_10 :=
  Block.pass (b := (Block.add (Block.part data28_7 1641 2389) (Block.part data28_8 0 341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_7 1641 2389 (by decide +kernel)) (Block.ok.part holds28_8 0 341 (by decide +kernel)))

theorem holds27_9 : Block.ok 16 data27_9 :=
  Block.pass (b := (Block.add (Block.part data28_6 2616 1413) (Block.part data28_7 0 1641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_6 2616 1413 (by decide +kernel)) (Block.ok.part holds28_7 0 1641 (by decide +kernel)))

theorem holds27_8 : Block.ok 16 data27_8 :=
  Block.pass (b := (Block.add (Block.part data28_5 3180 850) (Block.part data28_6 0 2616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_5 3180 850 (by decide +kernel)) (Block.ok.part holds28_6 0 2616 (by decide +kernel)))

theorem holds27_7 : Block.ok 16 data27_7 :=
  Block.pass (b := (Block.add (Block.part data28_4 3660 370) (Block.part data28_5 0 3180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_4 3660 370 (by decide +kernel)) (Block.ok.part holds28_5 0 3180 (by decide +kernel)))

theorem holds27_6 : Block.ok 16 data27_6 :=
  Block.pass (b := (Block.part data28_4 233 3427)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_4 233 3427 (by decide +kernel))

theorem holds27_5 : Block.ok 16 data27_5 :=
  Block.pass (b := (Block.add (Block.part data28_3 1244 2786) (Block.part data28_4 0 233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_3 1244 2786 (by decide +kernel)) (Block.ok.part holds28_4 0 233 (by decide +kernel)))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.add (Block.part data28_2 2492 1538) (Block.part data28_3 0 1244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 2492 1538 (by decide +kernel)) (Block.ok.part holds28_3 0 1244 (by decide +kernel)))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_1 3619 411) (Block.part data28_2 0 2492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 3619 411 (by decide +kernel)) (Block.ok.part holds28_2 0 2492 (by decide +kernel)))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.part data28_1 959 2660)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_1 959 2660 (by decide +kernel))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_0 2225 1804) (Block.part data28_1 0 959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 2225 1804 (by decide +kernel)) (Block.ok.part holds28_1 0 959 (by decide +kernel)))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 2225)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 2225 (by decide +kernel))

theorem holds26_44 : Block.ok 16 data26_44 :=
  Block.pass (b := (Block.add (Block.part data27_39 3822 187) data27_40)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_39 3822 187 (by decide +kernel)) holds27_40)

theorem holds26_43 : Block.ok 16 data26_43 :=
  Block.pass (b := (Block.add (Block.part data27_38 3711 299) (Block.part data27_39 0 3822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_38 3711 299 (by decide +kernel)) (Block.ok.part holds27_39 0 3822 (by decide +kernel)))

theorem holds26_42 : Block.ok 16 data26_42 :=
  Block.pass (b := (Block.add (Block.part data27_37 3567 442) (Block.part data27_38 0 3711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_37 3567 442 (by decide +kernel)) (Block.ok.part holds27_38 0 3711 (by decide +kernel)))

theorem holds26_41 : Block.ok 16 data26_41 :=
  Block.pass (b := (Block.add (Block.part data27_36 3456 553) (Block.part data27_37 0 3567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_36 3456 553 (by decide +kernel)) (Block.ok.part holds27_37 0 3567 (by decide +kernel)))

theorem holds26_40 : Block.ok 16 data26_40 :=
  Block.pass (b := (Block.add (Block.part data27_35 3503 507) (Block.part data27_36 0 3456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_35 3503 507 (by decide +kernel)) (Block.ok.part holds27_36 0 3456 (by decide +kernel)))

theorem holds26_39 : Block.ok 16 data26_39 :=
  Block.pass (b := (Block.add (Block.part data27_34 3552 457) (Block.part data27_35 0 3503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_34 3552 457 (by decide +kernel)) (Block.ok.part holds27_35 0 3503 (by decide +kernel)))

theorem holds26_38 : Block.ok 16 data26_38 :=
  Block.pass (b := (Block.add (Block.part data27_33 3804 206) (Block.part data27_34 0 3552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_33 3804 206 (by decide +kernel)) (Block.ok.part holds27_34 0 3552 (by decide +kernel)))

theorem holds26_37 : Block.ok 16 data26_37 :=
  Block.pass (b := (Block.add (Block.part data27_32 3926 83) (Block.part data27_33 0 3804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_32 3926 83 (by decide +kernel)) (Block.ok.part holds27_33 0 3804 (by decide +kernel)))

theorem holds26_36 : Block.ok 16 data26_36 :=
  Block.pass (b := (Block.part data27_32 50 3876)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_32 50 3876 (by decide +kernel))

theorem holds26_35 : Block.ok 16 data26_35 :=
  Block.pass (b := (Block.add (Block.part data27_31 244 3765) (Block.part data27_32 0 50))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_31 244 3765 (by decide +kernel)) (Block.ok.part holds27_32 0 50 (by decide +kernel)))

theorem holds26_34 : Block.ok 16 data26_34 :=
  Block.pass (b := (Block.add (Block.part data27_30 438 3572) (Block.part data27_31 0 244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_30 438 3572 (by decide +kernel)) (Block.ok.part holds27_31 0 244 (by decide +kernel)))

theorem holds26_33 : Block.ok 16 data26_33 :=
  Block.pass (b := (Block.add (Block.part data27_29 625 3384) (Block.part data27_30 0 438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_29 625 3384 (by decide +kernel)) (Block.ok.part holds27_30 0 438 (by decide +kernel)))

theorem holds26_32 : Block.ok 16 data26_32 :=
  Block.pass (b := (Block.add (Block.part data27_28 809 3201) (Block.part data27_29 0 625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_28 809 3201 (by decide +kernel)) (Block.ok.part holds27_29 0 625 (by decide +kernel)))

theorem holds26_31 : Block.ok 16 data26_31 :=
  Block.pass (b := (Block.add (Block.part data27_27 1095 2914) (Block.part data27_28 0 809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_27 1095 2914 (by decide +kernel)) (Block.ok.part holds27_28 0 809 (by decide +kernel)))

theorem holds26_30 : Block.ok 16 data26_30 :=
  Block.pass (b := (Block.add (Block.part data27_26 1215 2794) (Block.part data27_27 0 1095))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_26 1215 2794 (by decide +kernel)) (Block.ok.part holds27_27 0 1095 (by decide +kernel)))

theorem holds26_29 : Block.ok 16 data26_29 :=
  Block.pass (b := (Block.add (Block.part data27_25 1267 2743) (Block.part data27_26 0 1215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_25 1267 2743 (by decide +kernel)) (Block.ok.part holds27_26 0 1215 (by decide +kernel)))

theorem holds26_28 : Block.ok 16 data26_28 :=
  Block.pass (b := (Block.add (Block.part data27_24 1319 2690) (Block.part data27_25 0 1267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_24 1319 2690 (by decide +kernel)) (Block.ok.part holds27_25 0 1267 (by decide +kernel)))

theorem holds26_27 : Block.ok 16 data26_27 :=
  Block.pass (b := (Block.add (Block.part data27_23 1383 2627) (Block.part data27_24 0 1319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_23 1383 2627 (by decide +kernel)) (Block.ok.part holds27_24 0 1319 (by decide +kernel)))

theorem holds26_26 : Block.ok 16 data26_26 :=
  Block.pass (b := (Block.add (Block.part data27_22 1489 2520) (Block.part data27_23 0 1383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_22 1489 2520 (by decide +kernel)) (Block.ok.part holds27_23 0 1383 (by decide +kernel)))

theorem holds26_25 : Block.ok 16 data26_25 :=
  Block.pass (b := (Block.add (Block.part data27_21 1752 2257) (Block.part data27_22 0 1489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_21 1752 2257 (by decide +kernel)) (Block.ok.part holds27_22 0 1489 (by decide +kernel)))

theorem holds26_24 : Block.ok 16 data26_24 :=
  Block.pass (b := (Block.add (Block.part data27_20 2072 1938) (Block.part data27_21 0 1752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_20 2072 1938 (by decide +kernel)) (Block.ok.part holds27_21 0 1752 (by decide +kernel)))

theorem holds26_23 : Block.ok 16 data26_23 :=
  Block.pass (b := (Block.add (Block.part data27_19 2466 1543) (Block.part data27_20 0 2072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_19 2466 1543 (by decide +kernel)) (Block.ok.part holds27_20 0 2072 (by decide +kernel)))

theorem holds26_22 : Block.ok 16 data26_22 :=
  Block.pass (b := (Block.add (Block.part data27_18 2894 1115) (Block.part data27_19 0 2466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_18 2894 1115 (by decide +kernel)) (Block.ok.part holds27_19 0 2466 (by decide +kernel)))

theorem holds26_21 : Block.ok 16 data26_21 :=
  Block.pass (b := (Block.add (Block.part data27_17 3325 685) (Block.part data27_18 0 2894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_17 3325 685 (by decide +kernel)) (Block.ok.part holds27_18 0 2894 (by decide +kernel)))

theorem holds26_20 : Block.ok 16 data26_20 :=
  Block.pass (b := (Block.add (Block.part data27_16 3821 188) (Block.part data27_17 0 3325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_16 3821 188 (by decide +kernel)) (Block.ok.part holds27_17 0 3325 (by decide +kernel)))

theorem holds26_19 : Block.ok 16 data26_19 :=
  Block.pass (b := (Block.part data27_16 303 3518)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_16 303 3518 (by decide +kernel))

theorem holds26_18 : Block.ok 16 data26_18 :=
  Block.pass (b := (Block.add (Block.part data27_15 643 3367) (Block.part data27_16 0 303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_15 643 3367 (by decide +kernel)) (Block.ok.part holds27_16 0 303 (by decide +kernel)))

theorem holds26_17 : Block.ok 16 data26_17 :=
  Block.pass (b := (Block.add (Block.part data27_14 972 3037) (Block.part data27_15 0 643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_14 972 3037 (by decide +kernel)) (Block.ok.part holds27_15 0 643 (by decide +kernel)))
