module

public import PeakReview.Proofs.Edge16S021.Part00034

/-! Terminal root 16. The kernel checks every transition on 167,119 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S021
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_37 917 3072) (Block.part data22_38 0 481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 917 3072 (by decide +kernel)) (Block.ok.part holds22_38 0 481 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_36 1190 2798) (Block.part data22_37 0 917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 1190 2798 (by decide +kernel)) (Block.ok.part holds22_37 0 917 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_35 1549 2440) (Block.part data22_36 0 1190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 1549 2440 (by decide +kernel)) (Block.ok.part holds22_36 0 1190 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_34 2088 1901) (Block.part data22_35 0 1549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 2088 1901 (by decide +kernel)) (Block.ok.part holds22_35 0 1549 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_33 2687 1301) (Block.part data22_34 0 2088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 2687 1301 (by decide +kernel)) (Block.ok.part holds22_34 0 2088 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_32 3088 901) (Block.part data22_33 0 2687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 3088 901 (by decide +kernel)) (Block.ok.part holds22_33 0 2687 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_31 3526 462) (Block.part data22_32 0 3088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 3526 462 (by decide +kernel)) (Block.ok.part holds22_32 0 3088 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_30 3783 206) (Block.part data22_31 0 3526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 3783 206 (by decide +kernel)) (Block.ok.part holds22_31 0 3526 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.part data22_30 89 3694)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_30 89 3694 (by decide +kernel))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_29 440 3548) (Block.part data22_30 0 89))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 440 3548 (by decide +kernel)) (Block.ok.part holds22_30 0 89 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_28 812 3177) (Block.part data22_29 0 440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 812 3177 (by decide +kernel)) (Block.ok.part holds22_29 0 440 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_27 1181 2807) (Block.part data22_28 0 812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 1181 2807 (by decide +kernel)) (Block.ok.part holds22_28 0 812 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_26 1611 2378) (Block.part data22_27 0 1181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 1611 2378 (by decide +kernel)) (Block.ok.part holds22_27 0 1181 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_25 2024 1965) (Block.part data22_26 0 1611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 2024 1965 (by decide +kernel)) (Block.ok.part holds22_26 0 1611 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_24 2519 1469) (Block.part data22_25 0 2024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 2519 1469 (by decide +kernel)) (Block.ok.part holds22_25 0 2024 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_23 2990 999) (Block.part data22_24 0 2519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 2990 999 (by decide +kernel)) (Block.ok.part holds22_24 0 2519 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_22 3523 465) (Block.part data22_23 0 2990))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 3523 465 (by decide +kernel)) (Block.ok.part holds22_23 0 2990 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.part data22_22 45 3478)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_22 45 3478 (by decide +kernel))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_21 474 3515) (Block.part data22_22 0 45))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 474 3515 (by decide +kernel)) (Block.ok.part holds22_22 0 45 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_20 1090 2898) (Block.part data22_21 0 474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 1090 2898 (by decide +kernel)) (Block.ok.part holds22_21 0 474 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_19 1621 2368) (Block.part data22_20 0 1090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 1621 2368 (by decide +kernel)) (Block.ok.part holds22_20 0 1090 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_18 2184 1804) (Block.part data22_19 0 1621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 2184 1804 (by decide +kernel)) (Block.ok.part holds22_19 0 1621 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_17 2748 1241) (Block.part data22_18 0 2184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 2748 1241 (by decide +kernel)) (Block.ok.part holds22_18 0 2184 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_16 3170 819) (Block.part data22_17 0 2748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 3170 819 (by decide +kernel)) (Block.ok.part holds22_17 0 2748 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_15 3480 508) (Block.part data22_16 0 3170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 3480 508 (by decide +kernel)) (Block.ok.part holds22_16 0 3170 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_14 3689 300) (Block.part data22_15 0 3480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 3689 300 (by decide +kernel)) (Block.ok.part holds22_15 0 3480 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_13 3900 88) (Block.part data22_14 0 3689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 3900 88 (by decide +kernel)) (Block.ok.part holds22_14 0 3689 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.part data22_13 141 3759)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_13 141 3759 (by decide +kernel))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_12 478 3511) (Block.part data22_13 0 141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 478 3511 (by decide +kernel)) (Block.ok.part holds22_13 0 141 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_11 809 3179) (Block.part data22_12 0 478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 809 3179 (by decide +kernel)) (Block.ok.part holds22_12 0 478 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_10 1002 2987) (Block.part data22_11 0 809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1002 2987 (by decide +kernel)) (Block.ok.part holds22_11 0 809 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_9 1274 2714) (Block.part data22_10 0 1002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1274 2714 (by decide +kernel)) (Block.ok.part holds22_10 0 1002 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_8 1551 2438) (Block.part data22_9 0 1274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1551 2438 (by decide +kernel)) (Block.ok.part holds22_9 0 1274 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_7 1770 2219) (Block.part data22_8 0 1551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 1770 2219 (by decide +kernel)) (Block.ok.part holds22_8 0 1551 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 2081 1907) (Block.part data22_7 0 1770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2081 1907 (by decide +kernel)) (Block.ok.part holds22_7 0 1770 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 2552 1437) (Block.part data22_6 0 2081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2552 1437 (by decide +kernel)) (Block.ok.part holds22_6 0 2081 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 2892 1096) (Block.part data22_5 0 2552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2892 1096 (by decide +kernel)) (Block.ok.part holds22_5 0 2552 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 3106 883) (Block.part data22_4 0 2892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3106 883 (by decide +kernel)) (Block.ok.part holds22_4 0 2892 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 3302 686) (Block.part data22_3 0 3106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3302 686 (by decide +kernel)) (Block.ok.part holds22_3 0 3106 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 3601 388) (Block.part data22_2 0 3302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3601 388 (by decide +kernel)) (Block.ok.part holds22_2 0 3302 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3855 133) (Block.part data22_1 0 3601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3855 133 (by decide +kernel)) (Block.ok.part holds22_1 0 3601 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3855)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3855 (by decide +kernel))
