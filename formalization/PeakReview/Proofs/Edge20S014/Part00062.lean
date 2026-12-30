module

public import PeakReview.Proofs.Edge20S014.Part00055

/-! Terminal root 20. The kernel checks every transition on 167,025 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 3832 169) (Block.add data15_10 (Block.part data15_11 0 802)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 3832 169 (by decide +kernel)) (Block.ok.add holds15_10 (Block.ok.part holds15_11 0 802 (by decide +kernel))))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 2771 1231) (Block.part data15_9 0 3832))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 2771 1231 (by decide +kernel)) (Block.ok.part holds15_9 0 3832 (by decide +kernel)))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 1763 2238) (Block.part data15_8 0 2771))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 1763 2238 (by decide +kernel)) (Block.ok.part holds15_8 0 2771 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 808 3193) (Block.part data15_7 0 1763))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 808 3193 (by decide +kernel)) (Block.ok.part holds15_7 0 1763 (by decide +kernel)))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 3767 234) (Block.add data15_5 (Block.part data15_6 0 808)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 3767 234 (by decide +kernel)) (Block.ok.add holds15_5 (Block.ok.part holds15_6 0 808 (by decide +kernel))))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 2778 1223) (Block.part data15_4 0 3767))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 2778 1223 (by decide +kernel)) (Block.ok.part holds15_4 0 3767 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 1879 2123) (Block.part data15_3 0 2778))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 1879 2123 (by decide +kernel)) (Block.ok.part holds15_3 0 2778 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1047 2954) (Block.part data15_2 0 1879))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1047 2954 (by decide +kernel)) (Block.ok.part holds15_2 0 1879 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1047))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1047 (by decide +kernel)))

theorem holds13_37 : Block.ok 20 data13_37 :=
  Block.pass (b := (Block.add (Block.part data14_47 3020 991) data14_48)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_47 3020 991 (by decide +kernel)) holds14_48)

theorem holds13_36 : Block.ok 20 data13_36 :=
  Block.pass (b := (Block.add (Block.part data14_46 1994 2017) (Block.part data14_47 0 3020))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_46 1994 2017 (by decide +kernel)) (Block.ok.part holds14_47 0 3020 (by decide +kernel)))

theorem holds13_35 : Block.ok 20 data13_35 :=
  Block.pass (b := (Block.add (Block.part data14_45 824 3187) (Block.part data14_46 0 1994))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_45 824 3187 (by decide +kernel)) (Block.ok.part holds14_46 0 1994 (by decide +kernel)))

theorem holds13_34 : Block.ok 20 data13_34 :=
  Block.pass (b := (Block.add (Block.part data14_43 3693 318) (Block.add data14_44 (Block.part data14_45 0 824)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_43 3693 318 (by decide +kernel)) (Block.ok.add holds14_44 (Block.ok.part holds14_45 0 824 (by decide +kernel))))

theorem holds13_33 : Block.ok 20 data13_33 :=
  Block.pass (b := (Block.add (Block.part data14_42 2574 1437) (Block.part data14_43 0 3693))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_42 2574 1437 (by decide +kernel)) (Block.ok.part holds14_43 0 3693 (by decide +kernel)))

theorem holds13_32 : Block.ok 20 data13_32 :=
  Block.pass (b := (Block.add (Block.part data14_41 1542 2469) (Block.part data14_42 0 2574))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_41 1542 2469 (by decide +kernel)) (Block.ok.part holds14_42 0 2574 (by decide +kernel)))

theorem holds13_31 : Block.ok 20 data13_31 :=
  Block.pass (b := (Block.add (Block.part data14_40 420 3591) (Block.part data14_41 0 1542))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_40 420 3591 (by decide +kernel)) (Block.ok.part holds14_41 0 1542 (by decide +kernel)))

theorem holds13_30 : Block.ok 20 data13_30 :=
  Block.pass (b := (Block.add (Block.part data14_38 3207 804) (Block.add data14_39 (Block.part data14_40 0 420)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_38 3207 804 (by decide +kernel)) (Block.ok.add holds14_39 (Block.ok.part holds14_40 0 420 (by decide +kernel))))

theorem holds13_29 : Block.ok 20 data13_29 :=
  Block.pass (b := (Block.add (Block.part data14_37 2058 1953) (Block.part data14_38 0 3207))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_37 2058 1953 (by decide +kernel)) (Block.ok.part holds14_38 0 3207 (by decide +kernel)))

theorem holds13_28 : Block.ok 20 data13_28 :=
  Block.pass (b := (Block.add (Block.part data14_36 837 3174) (Block.part data14_37 0 2058))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_36 837 3174 (by decide +kernel)) (Block.ok.part holds14_37 0 2058 (by decide +kernel)))

theorem holds13_27 : Block.ok 20 data13_27 :=
  Block.pass (b := (Block.add (Block.part data14_34 3512 500) (Block.add data14_35 (Block.part data14_36 0 837)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_34 3512 500 (by decide +kernel)) (Block.ok.add holds14_35 (Block.ok.part holds14_36 0 837 (by decide +kernel))))

theorem holds13_26 : Block.ok 20 data13_26 :=
  Block.pass (b := (Block.add (Block.part data14_33 2285 1726) (Block.part data14_34 0 3512))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_33 2285 1726 (by decide +kernel)) (Block.ok.part holds14_34 0 3512 (by decide +kernel)))

theorem holds13_25 : Block.ok 20 data13_25 :=
  Block.pass (b := (Block.add (Block.part data14_32 1039 2972) (Block.part data14_33 0 2285))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_32 1039 2972 (by decide +kernel)) (Block.ok.part holds14_33 0 2285 (by decide +kernel)))

theorem holds13_24 : Block.ok 20 data13_24 :=
  Block.pass (b := (Block.add (Block.part data14_30 3914 97) (Block.add data14_31 (Block.part data14_32 0 1039)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_30 3914 97 (by decide +kernel)) (Block.ok.add holds14_31 (Block.ok.part holds14_32 0 1039 (by decide +kernel))))

theorem holds13_23 : Block.ok 20 data13_23 :=
  Block.pass (b := (Block.add (Block.part data14_29 2746 1266) (Block.part data14_30 0 3914))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_29 2746 1266 (by decide +kernel)) (Block.ok.part holds14_30 0 3914 (by decide +kernel)))

theorem holds13_22 : Block.ok 20 data13_22 :=
  Block.pass (b := (Block.add (Block.part data14_28 1622 2389) (Block.part data14_29 0 2746))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_28 1622 2389 (by decide +kernel)) (Block.ok.part holds14_29 0 2746 (by decide +kernel)))

theorem holds13_21 : Block.ok 20 data13_21 :=
  Block.pass (b := (Block.add (Block.part data14_27 429 3582) (Block.part data14_28 0 1622))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_27 429 3582 (by decide +kernel)) (Block.ok.part holds14_28 0 1622 (by decide +kernel)))

theorem holds13_20 : Block.ok 20 data13_20 :=
  Block.pass (b := (Block.add (Block.part data14_25 3257 754) (Block.add data14_26 (Block.part data14_27 0 429)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_25 3257 754 (by decide +kernel)) (Block.ok.add holds14_26 (Block.ok.part holds14_27 0 429 (by decide +kernel))))

theorem holds13_19 : Block.ok 20 data13_19 :=
  Block.pass (b := (Block.add (Block.part data14_24 2120 1892) (Block.part data14_25 0 3257))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_24 2120 1892 (by decide +kernel)) (Block.ok.part holds14_25 0 3257 (by decide +kernel)))

theorem holds13_18 : Block.ok 20 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_23 921 3090) (Block.part data14_24 0 2120))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_23 921 3090 (by decide +kernel)) (Block.ok.part holds14_24 0 2120 (by decide +kernel)))

theorem holds13_17 : Block.ok 20 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_21 3692 319) (Block.add data14_22 (Block.part data14_23 0 921)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 3692 319 (by decide +kernel)) (Block.ok.add holds14_22 (Block.ok.part holds14_23 0 921 (by decide +kernel))))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_20 2528 1483) (Block.part data14_21 0 3692))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 2528 1483 (by decide +kernel)) (Block.ok.part holds14_21 0 3692 (by decide +kernel)))

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_19 1322 2690) (Block.part data14_20 0 2528))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 1322 2690 (by decide +kernel)) (Block.ok.part holds14_20 0 2528 (by decide +kernel)))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_18 100 3911) (Block.part data14_19 0 1322))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 100 3911 (by decide +kernel)) (Block.ok.part holds14_19 0 1322 (by decide +kernel)))

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_16 2924 1087) (Block.add data14_17 (Block.part data14_18 0 100)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 2924 1087 (by decide +kernel)) (Block.ok.add holds14_17 (Block.ok.part holds14_18 0 100 (by decide +kernel))))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_15 1605 2406) (Block.part data14_16 0 2924))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 1605 2406 (by decide +kernel)) (Block.ok.part holds14_16 0 2924 (by decide +kernel)))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_14 512 3500) (Block.part data14_15 0 1605))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 512 3500 (by decide +kernel)) (Block.ok.part holds14_15 0 1605 (by decide +kernel)))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 3370 641) (Block.add data14_13 (Block.part data14_14 0 512)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 3370 641 (by decide +kernel)) (Block.ok.add holds14_13 (Block.ok.part holds14_14 0 512 (by decide +kernel))))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 2310 1701) (Block.part data14_12 0 3370))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 2310 1701 (by decide +kernel)) (Block.ok.part holds14_12 0 3370 (by decide +kernel)))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 1224 2787) (Block.part data14_11 0 2310))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 1224 2787 (by decide +kernel)) (Block.ok.part holds14_11 0 2310 (by decide +kernel)))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 119 3893) (Block.part data14_10 0 1224))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 119 3893 (by decide +kernel)) (Block.ok.part holds14_10 0 1224 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 3030 981) (Block.add data14_8 (Block.part data14_9 0 119)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 3030 981 (by decide +kernel)) (Block.ok.add holds14_8 (Block.ok.part holds14_9 0 119 (by decide +kernel))))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 1869 2142) (Block.part data14_7 0 3030))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 1869 2142 (by decide +kernel)) (Block.ok.part holds14_7 0 3030 (by decide +kernel)))
