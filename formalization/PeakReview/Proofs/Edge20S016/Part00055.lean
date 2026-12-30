module

public import PeakReview.Proofs.Edge20S016.Part00048

/-! Terminal root 20. The kernel checks every transition on 167,845 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_34 : Block.ok 20 data15_34 :=
  Block.pass (b := (Block.add (Block.part data16_41 2159 1825) (Block.part data16_42 0 2902))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_41 2159 1825 (by decide +kernel)) (Block.ok.part holds16_42 0 2902 (by decide +kernel)))

theorem holds15_33 : Block.ok 20 data15_33 :=
  Block.pass (b := (Block.add (Block.part data16_40 1524 2461) (Block.part data16_41 0 2159))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_40 1524 2461 (by decide +kernel)) (Block.ok.part holds16_41 0 2159 (by decide +kernel)))

theorem holds15_32 : Block.ok 20 data15_32 :=
  Block.pass (b := (Block.add (Block.part data16_39 1001 2984) (Block.part data16_40 0 1524))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_39 1001 2984 (by decide +kernel)) (Block.ok.part holds16_40 0 1524 (by decide +kernel)))

theorem holds15_31 : Block.ok 20 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_38 523 3461) (Block.part data16_39 0 1001))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_38 523 3461 (by decide +kernel)) (Block.ok.part holds16_39 0 1001 (by decide +kernel)))

theorem holds15_30 : Block.ok 20 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_36 3897 88) (Block.add data16_37 (Block.part data16_38 0 523)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_36 3897 88 (by decide +kernel)) (Block.ok.add holds16_37 (Block.ok.part holds16_38 0 523 (by decide +kernel))))

theorem holds15_29 : Block.ok 20 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_35 3194 790) (Block.part data16_36 0 3897))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 3194 790 (by decide +kernel)) (Block.ok.part holds16_36 0 3897 (by decide +kernel)))

theorem holds15_28 : Block.ok 20 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_34 2485 1500) (Block.part data16_35 0 3194))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_34 2485 1500 (by decide +kernel)) (Block.ok.part holds16_35 0 3194 (by decide +kernel)))

theorem holds15_27 : Block.ok 20 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_33 1706 2279) (Block.part data16_34 0 2485))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 1706 2279 (by decide +kernel)) (Block.ok.part holds16_34 0 2485 (by decide +kernel)))

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_32 850 3134) (Block.part data16_33 0 1706))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 850 3134 (by decide +kernel)) (Block.ok.part holds16_33 0 1706 (by decide +kernel)))

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_31 76 3909) (Block.part data16_32 0 850))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 76 3909 (by decide +kernel)) (Block.ok.part holds16_32 0 850 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_29 3062 922) (Block.add data16_30 (Block.part data16_31 0 76)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 3062 922 (by decide +kernel)) (Block.ok.add holds16_30 (Block.ok.part holds16_31 0 76 (by decide +kernel))))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_28 1950 2035) (Block.part data16_29 0 3062))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 1950 2035 (by decide +kernel)) (Block.ok.part holds16_29 0 3062 (by decide +kernel)))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_27 874 3111) (Block.part data16_28 0 1950))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 874 3111 (by decide +kernel)) (Block.ok.part holds16_28 0 1950 (by decide +kernel)))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_25 3969 16) (Block.add data16_26 (Block.part data16_27 0 874)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 3969 16 (by decide +kernel)) (Block.ok.add holds16_26 (Block.ok.part holds16_27 0 874 (by decide +kernel))))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_24 3005 980) (Block.part data16_25 0 3969))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 3005 980 (by decide +kernel)) (Block.ok.part holds16_25 0 3969 (by decide +kernel)))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_23 1855 2129) (Block.part data16_24 0 3005))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 1855 2129 (by decide +kernel)) (Block.ok.part holds16_24 0 3005 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_22 743 3242) (Block.part data16_23 0 1855))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 743 3242 (by decide +kernel)) (Block.ok.part holds16_23 0 1855 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_20 3574 410) (Block.add data16_21 (Block.part data16_22 0 743)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 3574 410 (by decide +kernel)) (Block.ok.add holds16_21 (Block.ok.part holds16_22 0 743 (by decide +kernel))))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_19 2469 1516) (Block.part data16_20 0 3574))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 2469 1516 (by decide +kernel)) (Block.ok.part holds16_20 0 3574 (by decide +kernel)))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_18 1419 2566) (Block.part data16_19 0 2469))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 1419 2566 (by decide +kernel)) (Block.ok.part holds16_19 0 2469 (by decide +kernel)))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_17 301 3683) (Block.part data16_18 0 1419))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 301 3683 (by decide +kernel)) (Block.ok.part holds16_18 0 1419 (by decide +kernel)))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_15 3325 660) (Block.add data16_16 (Block.part data16_17 0 301)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3325 660 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 301 (by decide +kernel))))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_14 2306 1678) (Block.part data16_15 0 3325))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2306 1678 (by decide +kernel)) (Block.ok.part holds16_15 0 3325 (by decide +kernel)))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_13 1258 2727) (Block.part data16_14 0 2306))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 1258 2727 (by decide +kernel)) (Block.ok.part holds16_14 0 2306 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_12 68 3917) (Block.part data16_13 0 1258))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 68 3917 (by decide +kernel)) (Block.ok.part holds16_13 0 1258 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_10 2882 1103) (Block.add data16_11 (Block.part data16_12 0 68)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 2882 1103 (by decide +kernel)) (Block.ok.add holds16_11 (Block.ok.part holds16_12 0 68 (by decide +kernel))))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_9 1946 2039) (Block.part data16_10 0 2882))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1946 2039 (by decide +kernel)) (Block.ok.part holds16_10 0 2882 (by decide +kernel)))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_8 1071 2913) (Block.part data16_9 0 1946))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 1071 2913 (by decide +kernel)) (Block.ok.part holds16_9 0 1946 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 134 3851) (Block.part data16_8 0 1071))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 134 3851 (by decide +kernel)) (Block.ok.part holds16_8 0 1071 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 3329 655) (Block.add data16_6 (Block.part data16_7 0 134)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3329 655 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 134 (by decide +kernel))))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 2683 1302) (Block.part data16_5 0 3329))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 2683 1302 (by decide +kernel)) (Block.ok.part holds16_5 0 3329 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 2009 1976) (Block.part data16_4 0 2683))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 2009 1976 (by decide +kernel)) (Block.ok.part holds16_4 0 2683 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 1326 2658) (Block.part data16_3 0 2009))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 1326 2658 (by decide +kernel)) (Block.ok.part holds16_3 0 2009 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 608 3377) (Block.part data16_2 0 1326))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 608 3377 (by decide +kernel)) (Block.ok.part holds16_2 0 1326 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 608))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 608 (by decide +kernel)))

theorem holds14_41 : Block.ok 20 data14_41 :=
  Block.pass (b := (Block.add (Block.part data15_52 2974 1023) data15_53)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_52 2974 1023 (by decide +kernel)) holds15_53)

theorem holds14_40 : Block.ok 20 data14_40 :=
  Block.pass (b := (Block.add (Block.part data15_51 1972 2026) (Block.part data15_52 0 2974))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_51 1972 2026 (by decide +kernel)) (Block.ok.part holds15_52 0 2974 (by decide +kernel)))

theorem holds14_39 : Block.ok 20 data14_39 :=
  Block.pass (b := (Block.add (Block.part data15_50 945 3052) (Block.part data15_51 0 1972))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_50 945 3052 (by decide +kernel)) (Block.ok.part holds15_51 0 1972 (by decide +kernel)))

theorem holds14_38 : Block.ok 20 data14_38 :=
  Block.pass (b := (Block.add (Block.part data15_48 3804 194) (Block.add data15_49 (Block.part data15_50 0 945)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_48 3804 194 (by decide +kernel)) (Block.ok.add holds15_49 (Block.ok.part holds15_50 0 945 (by decide +kernel))))

theorem holds14_37 : Block.ok 20 data14_37 :=
  Block.pass (b := (Block.add (Block.part data15_47 2773 1224) (Block.part data15_48 0 3804))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_47 2773 1224 (by decide +kernel)) (Block.ok.part holds15_48 0 3804 (by decide +kernel)))

theorem holds14_36 : Block.ok 20 data14_36 :=
  Block.pass (b := (Block.add (Block.part data15_46 1957 2040) (Block.part data15_47 0 2773))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_46 1957 2040 (by decide +kernel)) (Block.ok.part holds15_47 0 2773 (by decide +kernel)))

theorem holds14_35 : Block.ok 20 data14_35 :=
  Block.pass (b := (Block.add (Block.part data15_45 1018 2980) (Block.part data15_46 0 1957))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_45 1018 2980 (by decide +kernel)) (Block.ok.part holds15_46 0 1957 (by decide +kernel)))
