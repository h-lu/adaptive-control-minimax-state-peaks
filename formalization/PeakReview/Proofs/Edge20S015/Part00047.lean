module

public import PeakReview.Proofs.Edge20S015.Part00040

/-! Terminal root 20. The kernel checks every transition on 166,764 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S015
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_35 : Block.ok 20 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_36 677 3350) (Block.part data17_37 0 894))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 677 3350 (by decide +kernel)) (Block.ok.part holds17_37 0 894 (by decide +kernel)))

theorem holds16_34 : Block.ok 20 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_35 562 3465) (Block.part data17_36 0 677))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 562 3465 (by decide +kernel)) (Block.ok.part holds17_36 0 677 (by decide +kernel)))

theorem holds16_33 : Block.ok 20 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_34 519 3508) (Block.part data17_35 0 562))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 519 3508 (by decide +kernel)) (Block.ok.part holds17_35 0 562 (by decide +kernel)))

theorem holds16_32 : Block.ok 20 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_33 347 3680) (Block.part data17_34 0 519))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 347 3680 (by decide +kernel)) (Block.ok.part holds17_34 0 519 (by decide +kernel)))

theorem holds16_31 : Block.ok 20 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_32 145 3882) (Block.part data17_33 0 347))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 145 3882 (by decide +kernel)) (Block.ok.part holds17_33 0 347 (by decide +kernel)))

theorem holds16_30 : Block.ok 20 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_31 48 3979) (Block.part data17_32 0 145))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 48 3979 (by decide +kernel)) (Block.ok.part holds17_32 0 145 (by decide +kernel)))

theorem holds16_29 : Block.ok 20 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_29 3874 153) (Block.add data17_30 (Block.part data17_31 0 48)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 3874 153 (by decide +kernel)) (Block.ok.add holds17_30 (Block.ok.part holds17_31 0 48 (by decide +kernel))))

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_28 3649 378) (Block.part data17_29 0 3874))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 3649 378 (by decide +kernel)) (Block.ok.part holds17_29 0 3874 (by decide +kernel)))

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_27 3330 697) (Block.part data17_28 0 3649))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 3330 697 (by decide +kernel)) (Block.ok.part holds17_28 0 3649 (by decide +kernel)))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_26 3047 980) (Block.part data17_27 0 3330))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 3047 980 (by decide +kernel)) (Block.ok.part holds17_27 0 3330 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_25 2771 1256) (Block.part data17_26 0 3047))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 2771 1256 (by decide +kernel)) (Block.ok.part holds17_26 0 3047 (by decide +kernel)))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_24 2470 1557) (Block.part data17_25 0 2771))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 2470 1557 (by decide +kernel)) (Block.ok.part holds17_25 0 2771 (by decide +kernel)))

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_23 2294 1733) (Block.part data17_24 0 2470))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 2294 1733 (by decide +kernel)) (Block.ok.part holds17_24 0 2470 (by decide +kernel)))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_22 2124 1903) (Block.part data17_23 0 2294))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 2124 1903 (by decide +kernel)) (Block.ok.part holds17_23 0 2294 (by decide +kernel)))

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_21 2065 1962) (Block.part data17_22 0 2124))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 2065 1962 (by decide +kernel)) (Block.ok.part holds17_22 0 2124 (by decide +kernel)))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_20 1955 2072) (Block.part data17_21 0 2065))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 1955 2072 (by decide +kernel)) (Block.ok.part holds17_21 0 2065 (by decide +kernel)))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_19 1850 2177) (Block.part data17_20 0 1955))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 1850 2177 (by decide +kernel)) (Block.ok.part holds17_20 0 1955 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_18 1559 2467) (Block.part data17_19 0 1850))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 1559 2467 (by decide +kernel)) (Block.ok.part holds17_19 0 1850 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_17 1172 2855) (Block.part data17_18 0 1559))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 1172 2855 (by decide +kernel)) (Block.ok.part holds17_18 0 1559 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_16 789 3238) (Block.part data17_17 0 1172))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 789 3238 (by decide +kernel)) (Block.ok.part holds17_17 0 1172 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_15 513 3514) (Block.part data17_16 0 789))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 513 3514 (by decide +kernel)) (Block.ok.part holds17_16 0 789 (by decide +kernel)))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_14 248 3779) (Block.part data17_15 0 513))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 248 3779 (by decide +kernel)) (Block.ok.part holds17_15 0 513 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_12 4022 5) (Block.add data17_13 (Block.part data17_14 0 248)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 4022 5 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 248 (by decide +kernel))))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_11 3778 249) (Block.part data17_12 0 4022))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3778 249 (by decide +kernel)) (Block.ok.part holds17_12 0 4022 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_10 3562 465) (Block.part data17_11 0 3778))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 3562 465 (by decide +kernel)) (Block.ok.part holds17_11 0 3778 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_9 3186 841) (Block.part data17_10 0 3562))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3186 841 (by decide +kernel)) (Block.ok.part holds17_10 0 3562 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_8 2909 1118) (Block.part data17_9 0 3186))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2909 1118 (by decide +kernel)) (Block.ok.part holds17_9 0 3186 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_7 2742 1285) (Block.part data17_8 0 2909))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 2742 1285 (by decide +kernel)) (Block.ok.part holds17_8 0 2909 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_6 2635 1392) (Block.part data17_7 0 2742))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2635 1392 (by decide +kernel)) (Block.ok.part holds17_7 0 2742 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_5 2762 1265) (Block.part data17_6 0 2635))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2762 1265 (by decide +kernel)) (Block.ok.part holds17_6 0 2635 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 2894 1133) (Block.part data17_5 0 2762))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 2894 1133 (by decide +kernel)) (Block.ok.part holds17_5 0 2762 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 3168 859) (Block.part data17_4 0 2894))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3168 859 (by decide +kernel)) (Block.ok.part holds17_4 0 2894 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 3464 563) (Block.part data17_3 0 3168))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3464 563 (by decide +kernel)) (Block.ok.part holds17_3 0 3168 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3777 250) (Block.part data17_2 0 3464))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3777 250 (by decide +kernel)) (Block.ok.part holds17_2 0 3464 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3955 71) (Block.part data17_1 0 3777))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3955 71 (by decide +kernel)) (Block.ok.part holds17_1 0 3777 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3955)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3955 (by decide +kernel))

theorem holds15_47 : Block.ok 20 data15_47 :=
  Block.pass (b := (Block.add (Block.part data16_53 3927 39) data16_54)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_53 3927 39 (by decide +kernel)) holds16_54)

theorem holds15_46 : Block.ok 20 data15_46 :=
  Block.pass (b := (Block.add (Block.part data16_52 3769 197) (Block.part data16_53 0 3927))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_52 3769 197 (by decide +kernel)) (Block.ok.part holds16_53 0 3927 (by decide +kernel)))

theorem holds15_45 : Block.ok 20 data15_45 :=
  Block.pass (b := (Block.add (Block.part data16_51 3627 339) (Block.part data16_52 0 3769))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_51 3627 339 (by decide +kernel)) (Block.ok.part holds16_52 0 3769 (by decide +kernel)))

theorem holds15_44 : Block.ok 20 data15_44 :=
  Block.pass (b := (Block.add (Block.part data16_50 3340 626) (Block.part data16_51 0 3627))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_50 3340 626 (by decide +kernel)) (Block.ok.part holds16_51 0 3627 (by decide +kernel)))

theorem holds15_43 : Block.ok 20 data15_43 :=
  Block.pass (b := (Block.add (Block.part data16_49 3043 923) (Block.part data16_50 0 3340))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_49 3043 923 (by decide +kernel)) (Block.ok.part holds16_50 0 3340 (by decide +kernel)))

theorem holds15_42 : Block.ok 20 data15_42 :=
  Block.pass (b := (Block.add (Block.part data16_48 2565 1401) (Block.part data16_49 0 3043))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_48 2565 1401 (by decide +kernel)) (Block.ok.part holds16_49 0 3043 (by decide +kernel)))
