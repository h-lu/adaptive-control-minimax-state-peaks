module

public import PeakReview.Proofs.Edge16S072.Part00062

/-! Terminal root 16. The kernel checks every transition on 167,347 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_26 1117 2904) (Block.part data17_27 0 2254))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 1117 2904 (by decide +kernel)) (Block.ok.part holds17_27 0 2254 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_24 3970 50) (Block.add data17_25 (Block.part data17_26 0 1117)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 3970 50 (by decide +kernel)) (Block.ok.add holds17_25 (Block.ok.part holds17_26 0 1117 (by decide +kernel))))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_23 2827 1194) (Block.part data17_24 0 3970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 2827 1194 (by decide +kernel)) (Block.ok.part holds17_24 0 3970 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_22 1807 2214) (Block.part data17_23 0 2827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 1807 2214 (by decide +kernel)) (Block.ok.part holds17_23 0 2827 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_21 575 3446) (Block.part data17_22 0 1807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 575 3446 (by decide +kernel)) (Block.ok.part holds17_22 0 1807 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_19 3472 549) (Block.add data17_20 (Block.part data17_21 0 575)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 3472 549 (by decide +kernel)) (Block.ok.add holds17_20 (Block.ok.part holds17_21 0 575 (by decide +kernel))))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_18 2379 1642) (Block.part data17_19 0 3472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 2379 1642 (by decide +kernel)) (Block.ok.part holds17_19 0 3472 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_17 1297 2724) (Block.part data17_18 0 2379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 1297 2724 (by decide +kernel)) (Block.ok.part holds17_18 0 2379 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 127 3893) (Block.part data17_17 0 1297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 127 3893 (by decide +kernel)) (Block.ok.part holds17_17 0 1297 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 3175 846) (Block.add data17_15 (Block.part data17_16 0 127)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 3175 846 (by decide +kernel)) (Block.ok.add holds17_15 (Block.ok.part holds17_16 0 127 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_13 2120 1901) (Block.part data17_14 0 3175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 2120 1901 (by decide +kernel)) (Block.ok.part holds17_14 0 3175 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 1239 2782) (Block.part data17_13 0 2120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 1239 2782 (by decide +kernel)) (Block.ok.part holds17_13 0 2120 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 367 3654) (Block.part data17_12 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 367 3654 (by decide +kernel)) (Block.ok.part holds17_12 0 1239 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 3473 548) (Block.add data17_10 (Block.part data17_11 0 367)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3473 548 (by decide +kernel)) (Block.ok.add holds17_10 (Block.ok.part holds17_11 0 367 (by decide +kernel))))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 2428 1592) (Block.part data17_9 0 3473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2428 1592 (by decide +kernel)) (Block.ok.part holds17_9 0 3473 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 1538 2483) (Block.part data17_8 0 2428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1538 2483 (by decide +kernel)) (Block.ok.part holds17_8 0 2428 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 654 3367) (Block.part data17_7 0 1538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 654 3367 (by decide +kernel)) (Block.ok.part holds17_7 0 1538 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 3843 178) (Block.add data17_5 (Block.part data17_6 0 654)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3843 178 (by decide +kernel)) (Block.ok.add holds17_5 (Block.ok.part holds17_6 0 654 (by decide +kernel))))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 2937 1084) (Block.part data17_4 0 3843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 2937 1084 (by decide +kernel)) (Block.ok.part holds17_4 0 3843 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2007 2014) (Block.part data17_3 0 2937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2007 2014 (by decide +kernel)) (Block.ok.part holds17_3 0 2937 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1072 2949) (Block.part data17_2 0 2007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1072 2949 (by decide +kernel)) (Block.ok.part holds17_2 0 2007 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1072 (by decide +kernel)))

theorem holds15_34 : Block.ok 16 data15_34 :=
  Block.pass (b := (Block.add (Block.part data16_49 2024 1935) data16_50)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_49 2024 1935 (by decide +kernel)) holds16_50)

theorem holds15_33 : Block.ok 16 data15_33 :=
  Block.pass (b := (Block.add (Block.part data16_48 111 3848) (Block.part data16_49 0 2024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_48 111 3848 (by decide +kernel)) (Block.ok.part holds16_49 0 2024 (by decide +kernel)))

theorem holds15_32 : Block.ok 16 data15_32 :=
  Block.pass (b := (Block.add (Block.part data16_46 2252 1707) (Block.add data16_47 (Block.part data16_48 0 111)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_46 2252 1707 (by decide +kernel)) (Block.ok.add holds16_47 (Block.ok.part holds16_48 0 111 (by decide +kernel))))

theorem holds15_31 : Block.ok 16 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_45 402 3557) (Block.part data16_46 0 2252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_45 402 3557 (by decide +kernel)) (Block.ok.part holds16_46 0 2252 (by decide +kernel)))

theorem holds15_30 : Block.ok 16 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_43 2504 1454) (Block.add data16_44 (Block.part data16_45 0 402)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_43 2504 1454 (by decide +kernel)) (Block.ok.add holds16_44 (Block.ok.part holds16_45 0 402 (by decide +kernel))))

theorem holds15_29 : Block.ok 16 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_42 560 3399) (Block.part data16_43 0 2504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_42 560 3399 (by decide +kernel)) (Block.ok.part holds16_43 0 2504 (by decide +kernel)))

theorem holds15_28 : Block.ok 16 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_40 2646 1312) (Block.add data16_41 (Block.part data16_42 0 560)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_40 2646 1312 (by decide +kernel)) (Block.ok.add holds16_41 (Block.ok.part holds16_42 0 560 (by decide +kernel))))

theorem holds15_27 : Block.ok 16 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_39 792 3167) (Block.part data16_40 0 2646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_39 792 3167 (by decide +kernel)) (Block.ok.part holds16_40 0 2646 (by decide +kernel)))

theorem holds15_26 : Block.ok 16 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_37 2878 1081) (Block.add data16_38 (Block.part data16_39 0 792)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_37 2878 1081 (by decide +kernel)) (Block.ok.add holds16_38 (Block.ok.part holds16_39 0 792 (by decide +kernel))))

theorem holds15_25 : Block.ok 16 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_36 905 3053) (Block.part data16_37 0 2878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_36 905 3053 (by decide +kernel)) (Block.ok.part holds16_37 0 2878 (by decide +kernel)))

theorem holds15_24 : Block.ok 16 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_34 2908 1051) (Block.add data16_35 (Block.part data16_36 0 905)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_34 2908 1051 (by decide +kernel)) (Block.ok.add holds16_35 (Block.ok.part holds16_36 0 905 (by decide +kernel))))

theorem holds15_23 : Block.ok 16 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_33 1073 2886) (Block.part data16_34 0 2908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 1073 2886 (by decide +kernel)) (Block.ok.part holds16_34 0 2908 (by decide +kernel)))

theorem holds15_22 : Block.ok 16 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_31 3221 738) (Block.add data16_32 (Block.part data16_33 0 1073)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 3221 738 (by decide +kernel)) (Block.ok.add holds16_32 (Block.ok.part holds16_33 0 1073 (by decide +kernel))))

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_30 1437 2522) (Block.part data16_31 0 3221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 1437 2522 (by decide +kernel)) (Block.ok.part holds16_31 0 3221 (by decide +kernel)))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_28 3629 330) (Block.add data16_29 (Block.part data16_30 0 1437)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 3629 330 (by decide +kernel)) (Block.ok.add holds16_29 (Block.ok.part holds16_30 0 1437 (by decide +kernel))))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_27 1868 2091) (Block.part data16_28 0 3629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 1868 2091 (by decide +kernel)) (Block.ok.part holds16_28 0 3629 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_26 17 3942) (Block.part data16_27 0 1868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 17 3942 (by decide +kernel)) (Block.ok.part holds16_27 0 1868 (by decide +kernel)))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_24 2093 1866) (Block.add data16_25 (Block.part data16_26 0 17)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 2093 1866 (by decide +kernel)) (Block.ok.add holds16_25 (Block.ok.part holds16_26 0 17 (by decide +kernel))))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_23 237 3722) (Block.part data16_24 0 2093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 237 3722 (by decide +kernel)) (Block.ok.part holds16_24 0 2093 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_21 2321 1637) (Block.add data16_22 (Block.part data16_23 0 237)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 2321 1637 (by decide +kernel)) (Block.ok.add holds16_22 (Block.ok.part holds16_23 0 237 (by decide +kernel))))
