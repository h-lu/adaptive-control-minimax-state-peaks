module

public import PeakReview.Proofs.Edge20S004.Part00041

/-! Terminal root 20. The kernel checks every transition on 166,984 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 2970 936) (Block.part data16_7 0 3654))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2970 936 (by decide +kernel)) (Block.ok.part holds16_7 0 3654 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 2472 1433) (Block.part data16_6 0 2970))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2472 1433 (by decide +kernel)) (Block.ok.part holds16_6 0 2970 (by decide +kernel)))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 1865 2041) (Block.part data16_5 0 2472))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1865 2041 (by decide +kernel)) (Block.ok.part holds16_5 0 2472 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 1411 2494) (Block.part data16_4 0 1865))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 1411 2494 (by decide +kernel)) (Block.ok.part holds16_4 0 1865 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 904 3002) (Block.part data16_3 0 1411))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 904 3002 (by decide +kernel)) (Block.ok.part holds16_3 0 1411 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 453 3452) (Block.part data16_2 0 904))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 453 3452 (by decide +kernel)) (Block.ok.part holds16_2 0 904 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 453))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 453 (by decide +kernel)))

theorem holds14_23 : Block.ok 20 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_26 2916 996) data15_27)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 2916 996 (by decide +kernel)) holds15_27)

theorem holds14_22 : Block.ok 20 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_25 2078 1834) (Block.part data15_26 0 2916))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 2078 1834 (by decide +kernel)) (Block.ok.part holds15_26 0 2916 (by decide +kernel)))

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_24 1229 2684) (Block.part data15_25 0 2078))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 1229 2684 (by decide +kernel)) (Block.ok.part holds15_25 0 2078 (by decide +kernel)))

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_23 511 3401) (Block.part data15_24 0 1229))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 511 3401 (by decide +kernel)) (Block.ok.part holds15_24 0 1229 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_21 3800 113) (Block.add data15_22 (Block.part data15_23 0 511)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 3800 113 (by decide +kernel)) (Block.ok.add holds15_22 (Block.ok.part holds15_23 0 511 (by decide +kernel))))

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_20 3162 750) (Block.part data15_21 0 3800))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 3162 750 (by decide +kernel)) (Block.ok.part holds15_21 0 3800 (by decide +kernel)))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_19 2564 1348) (Block.part data15_20 0 3162))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 2564 1348 (by decide +kernel)) (Block.ok.part holds15_20 0 3162 (by decide +kernel)))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_18 2011 1902) (Block.part data15_19 0 2564))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 2011 1902 (by decide +kernel)) (Block.ok.part holds15_19 0 2564 (by decide +kernel)))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_17 1565 2347) (Block.part data15_18 0 2011))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 1565 2347 (by decide +kernel)) (Block.ok.part holds15_18 0 2011 (by decide +kernel)))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_16 1093 2819) (Block.part data15_17 0 1565))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 1093 2819 (by decide +kernel)) (Block.ok.part holds15_17 0 1565 (by decide +kernel)))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_15 795 3118) (Block.part data15_16 0 1093))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 795 3118 (by decide +kernel)) (Block.ok.part holds15_16 0 1093 (by decide +kernel)))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_14 385 3527) (Block.part data15_15 0 795))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 385 3527 (by decide +kernel)) (Block.ok.part holds15_15 0 795 (by decide +kernel)))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_12 3893 20) (Block.add data15_13 (Block.part data15_14 0 385)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 3893 20 (by decide +kernel)) (Block.ok.add holds15_13 (Block.ok.part holds15_14 0 385 (by decide +kernel))))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_11 3543 369) (Block.part data15_12 0 3893))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 3543 369 (by decide +kernel)) (Block.ok.part holds15_12 0 3893 (by decide +kernel)))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_10 2943 969) (Block.part data15_11 0 3543))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 2943 969 (by decide +kernel)) (Block.ok.part holds15_11 0 3543 (by decide +kernel)))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 2237 1676) (Block.part data15_10 0 2943))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 2237 1676 (by decide +kernel)) (Block.ok.part holds15_10 0 2943 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 1465 2447) (Block.part data15_9 0 2237))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 1465 2447 (by decide +kernel)) (Block.ok.part holds15_9 0 2237 (by decide +kernel)))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 658 3254) (Block.part data15_8 0 1465))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 658 3254 (by decide +kernel)) (Block.ok.part holds15_8 0 1465 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_5 3887 25) (Block.add data15_6 (Block.part data15_7 0 658)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 3887 25 (by decide +kernel)) (Block.ok.add holds15_6 (Block.ok.part holds15_7 0 658 (by decide +kernel))))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 3172 740) (Block.part data15_5 0 3887))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 3172 740 (by decide +kernel)) (Block.ok.part holds15_5 0 3887 (by decide +kernel)))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 2407 1506) (Block.part data15_4 0 3172))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 2407 1506 (by decide +kernel)) (Block.ok.part holds15_4 0 3172 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 1653 2259) (Block.part data15_3 0 2407))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 1653 2259 (by decide +kernel)) (Block.ok.part holds15_3 0 2407 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 900 3012) (Block.part data15_2 0 1653))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 900 3012 (by decide +kernel)) (Block.ok.part holds15_2 0 1653 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 900))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 900 (by decide +kernel)))

theorem holds13_19 : Block.ok 20 data13_19 :=
  Block.pass (b := (Block.add (Block.part data14_22 2886 1098) data14_23)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_22 2886 1098 (by decide +kernel)) holds14_23)

theorem holds13_18 : Block.ok 20 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_21 1998 1987) (Block.part data14_22 0 2886))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 1998 1987 (by decide +kernel)) (Block.ok.part holds14_22 0 2886 (by decide +kernel)))

theorem holds13_17 : Block.ok 20 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_20 1035 2949) (Block.part data14_21 0 1998))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 1035 2949 (by decide +kernel)) (Block.ok.part holds14_21 0 1998 (by decide +kernel)))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_19 146 3839) (Block.part data14_20 0 1035))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 146 3839 (by decide +kernel)) (Block.ok.part holds14_20 0 1035 (by decide +kernel)))

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_17 3335 650) (Block.add data14_18 (Block.part data14_19 0 146)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 3335 650 (by decide +kernel)) (Block.ok.add holds14_18 (Block.ok.part holds14_19 0 146 (by decide +kernel))))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_16 2569 1415) (Block.part data14_17 0 3335))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 2569 1415 (by decide +kernel)) (Block.ok.part holds14_17 0 3335 (by decide +kernel)))

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_15 1871 2114) (Block.part data14_16 0 2569))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 1871 2114 (by decide +kernel)) (Block.ok.part holds14_16 0 2569 (by decide +kernel)))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_14 1199 2785) (Block.part data14_15 0 1871))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 1199 2785 (by decide +kernel)) (Block.ok.part holds14_15 0 1871 (by decide +kernel)))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_13 646 3339) (Block.part data14_14 0 1199))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 646 3339 (by decide +kernel)) (Block.ok.part holds14_14 0 1199 (by decide +kernel)))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 94 3890) (Block.part data14_13 0 646))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 94 3890 (by decide +kernel)) (Block.ok.part holds14_13 0 646 (by decide +kernel)))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_10 3504 481) (Block.add data14_11 (Block.part data14_12 0 94)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 3504 481 (by decide +kernel)) (Block.ok.add holds14_11 (Block.ok.part holds14_12 0 94 (by decide +kernel))))
