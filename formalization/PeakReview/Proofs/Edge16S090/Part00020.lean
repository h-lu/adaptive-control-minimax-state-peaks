module

public import PeakReview.Proofs.Edge16S090.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,395 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_42 : Block.ok 16 data24_42 :=
  Block.pass (b := (Block.add (Block.part data25_45 1424 2557) (Block.part data25_46 0 1960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_45 1424 2557 (by decide +kernel)) (Block.ok.part holds25_46 0 1960 (by decide +kernel)))

theorem holds24_41 : Block.ok 16 data24_41 :=
  Block.pass (b := (Block.add (Block.part data25_44 959 3022) (Block.part data25_45 0 1424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_44 959 3022 (by decide +kernel)) (Block.ok.part holds25_45 0 1424 (by decide +kernel)))

theorem holds24_40 : Block.ok 16 data24_40 :=
  Block.pass (b := (Block.add (Block.part data25_43 558 3423) (Block.part data25_44 0 959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_43 558 3423 (by decide +kernel)) (Block.ok.part holds25_44 0 959 (by decide +kernel)))

theorem holds24_39 : Block.ok 16 data24_39 :=
  Block.pass (b := (Block.add (Block.part data25_42 26 3955) (Block.part data25_43 0 558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_42 26 3955 (by decide +kernel)) (Block.ok.part holds25_43 0 558 (by decide +kernel)))

theorem holds24_38 : Block.ok 16 data24_38 :=
  Block.pass (b := (Block.add (Block.part data25_40 3570 411) (Block.add data25_41 (Block.part data25_42 0 26)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_40 3570 411 (by decide +kernel)) (Block.ok.add holds25_41 (Block.ok.part holds25_42 0 26 (by decide +kernel))))

theorem holds24_37 : Block.ok 16 data24_37 :=
  Block.pass (b := (Block.add (Block.part data25_39 3025 956) (Block.part data25_40 0 3570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_39 3025 956 (by decide +kernel)) (Block.ok.part holds25_40 0 3570 (by decide +kernel)))

theorem holds24_36 : Block.ok 16 data24_36 :=
  Block.pass (b := (Block.add (Block.part data25_38 2478 1503) (Block.part data25_39 0 3025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_38 2478 1503 (by decide +kernel)) (Block.ok.part holds25_39 0 3025 (by decide +kernel)))

theorem holds24_35 : Block.ok 16 data24_35 :=
  Block.pass (b := (Block.add (Block.part data25_37 2102 1879) (Block.part data25_38 0 2478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_37 2102 1879 (by decide +kernel)) (Block.ok.part holds25_38 0 2478 (by decide +kernel)))

theorem holds24_34 : Block.ok 16 data24_34 :=
  Block.pass (b := (Block.add (Block.part data25_36 1836 2145) (Block.part data25_37 0 2102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_36 1836 2145 (by decide +kernel)) (Block.ok.part holds25_37 0 2102 (by decide +kernel)))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part data25_35 1564 2417) (Block.part data25_36 0 1836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_35 1564 2417 (by decide +kernel)) (Block.ok.part holds25_36 0 1836 (by decide +kernel)))

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part data25_34 1447 2534) (Block.part data25_35 0 1564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_34 1447 2534 (by decide +kernel)) (Block.ok.part holds25_35 0 1564 (by decide +kernel)))

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part data25_33 1161 2820) (Block.part data25_34 0 1447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_33 1161 2820 (by decide +kernel)) (Block.ok.part holds25_34 0 1447 (by decide +kernel)))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.add (Block.part data25_32 955 3026) (Block.part data25_33 0 1161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_32 955 3026 (by decide +kernel)) (Block.ok.part holds25_33 0 1161 (by decide +kernel)))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part data25_31 602 3379) (Block.part data25_32 0 955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_31 602 3379 (by decide +kernel)) (Block.ok.part holds25_32 0 955 (by decide +kernel)))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part data25_30 377 3604) (Block.part data25_31 0 602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_30 377 3604 (by decide +kernel)) (Block.ok.part holds25_31 0 602 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part data25_29 310 3671) (Block.part data25_30 0 377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_29 310 3671 (by decide +kernel)) (Block.ok.part holds25_30 0 377 (by decide +kernel)))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part data25_28 102 3879) (Block.part data25_29 0 310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_28 102 3879 (by decide +kernel)) (Block.ok.part holds25_29 0 310 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part data25_26 3927 54) (Block.add data25_27 (Block.part data25_28 0 102)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_26 3927 54 (by decide +kernel)) (Block.ok.add holds25_27 (Block.ok.part holds25_28 0 102 (by decide +kernel))))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_25 3752 229) (Block.part data25_26 0 3927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_25 3752 229 (by decide +kernel)) (Block.ok.part holds25_26 0 3927 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_24 3460 521) (Block.part data25_25 0 3752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_24 3460 521 (by decide +kernel)) (Block.ok.part holds25_25 0 3752 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_23 3093 888) (Block.part data25_24 0 3460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 3093 888 (by decide +kernel)) (Block.ok.part holds25_24 0 3460 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_22 2736 1245) (Block.part data25_23 0 3093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 2736 1245 (by decide +kernel)) (Block.ok.part holds25_23 0 3093 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_21 2467 1514) (Block.part data25_22 0 2736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 2467 1514 (by decide +kernel)) (Block.ok.part holds25_22 0 2736 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_20 2055 1926) (Block.part data25_21 0 2467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 2055 1926 (by decide +kernel)) (Block.ok.part holds25_21 0 2467 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_19 1734 2247) (Block.part data25_20 0 2055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 1734 2247 (by decide +kernel)) (Block.ok.part holds25_20 0 2055 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_18 1436 2545) (Block.part data25_19 0 1734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 1436 2545 (by decide +kernel)) (Block.ok.part holds25_19 0 1734 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_17 1002 2979) (Block.part data25_18 0 1436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 1002 2979 (by decide +kernel)) (Block.ok.part holds25_18 0 1436 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_16 452 3529) (Block.part data25_17 0 1002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 452 3529 (by decide +kernel)) (Block.ok.part holds25_17 0 1002 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_15 35 3946) (Block.part data25_16 0 452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 35 3946 (by decide +kernel)) (Block.ok.part holds25_16 0 452 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_13 3416 565) (Block.add data25_14 (Block.part data25_15 0 35)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 3416 565 (by decide +kernel)) (Block.ok.add holds25_14 (Block.ok.part holds25_15 0 35 (by decide +kernel))))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_12 3064 917) (Block.part data25_13 0 3416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 3064 917 (by decide +kernel)) (Block.ok.part holds25_13 0 3416 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_11 2602 1379) (Block.part data25_12 0 3064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 2602 1379 (by decide +kernel)) (Block.ok.part holds25_12 0 3064 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_10 2098 1883) (Block.part data25_11 0 2602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 2098 1883 (by decide +kernel)) (Block.ok.part holds25_11 0 2602 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_9 1645 2336) (Block.part data25_10 0 2098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 1645 2336 (by decide +kernel)) (Block.ok.part holds25_10 0 2098 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_8 1343 2638) (Block.part data25_9 0 1645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 1343 2638 (by decide +kernel)) (Block.ok.part holds25_9 0 1645 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_7 1107 2874) (Block.part data25_8 0 1343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 1107 2874 (by decide +kernel)) (Block.ok.part holds25_8 0 1343 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_6 847 3134) (Block.part data25_7 0 1107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 847 3134 (by decide +kernel)) (Block.ok.part holds25_7 0 1107 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_5 570 3411) (Block.part data25_6 0 847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 570 3411 (by decide +kernel)) (Block.ok.part holds25_6 0 847 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_4 410 3571) (Block.part data25_5 0 570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 410 3571 (by decide +kernel)) (Block.ok.part holds25_5 0 570 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_3 250 3731) (Block.part data25_4 0 410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 250 3731 (by decide +kernel)) (Block.ok.part holds25_4 0 410 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 131 3850) (Block.part data25_3 0 250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 131 3850 (by decide +kernel)) (Block.ok.part holds25_3 0 250 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 3932 48) (Block.add data25_1 (Block.part data25_2 0 131)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 3932 48 (by decide +kernel)) (Block.ok.add holds25_1 (Block.ok.part holds25_2 0 131 (by decide +kernel))))
