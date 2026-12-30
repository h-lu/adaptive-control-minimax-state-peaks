module

public import PeakReview.Proofs.Edge20S004.Part00034

/-! Terminal root 20. The kernel checks every transition on 164,174 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_19 3883 97) (Block.part data17_20 0 3882))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 3883 97 (by decide +kernel)) (Block.ok.part holds17_20 0 3882 (by decide +kernel)))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_18 3924 57) (Block.part data17_19 0 3883))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 3924 57 (by decide +kernel)) (Block.ok.part holds17_19 0 3883 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.part data17_18 94 3830)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_18 94 3830 (by decide +kernel))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_17 379 3601) (Block.part data17_18 0 94))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 379 3601 (by decide +kernel)) (Block.ok.part holds17_18 0 94 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_16 703 3277) (Block.part data17_17 0 379))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 703 3277 (by decide +kernel)) (Block.ok.part holds17_17 0 379 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_15 983 2998) (Block.part data17_16 0 703))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 983 2998 (by decide +kernel)) (Block.ok.part holds17_16 0 703 (by decide +kernel)))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_14 1273 2707) (Block.part data17_15 0 983))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1273 2707 (by decide +kernel)) (Block.ok.part holds17_15 0 983 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_13 1414 2567) (Block.part data17_14 0 1273))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1414 2567 (by decide +kernel)) (Block.ok.part holds17_14 0 1273 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_12 1413 2567) (Block.part data17_13 0 1414))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 1413 2567 (by decide +kernel)) (Block.ok.part holds17_13 0 1414 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_11 1279 2701) (Block.part data17_12 0 1413))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 1279 2701 (by decide +kernel)) (Block.ok.part holds17_12 0 1413 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_10 1174 2807) (Block.part data17_11 0 1279))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1174 2807 (by decide +kernel)) (Block.ok.part holds17_11 0 1279 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_9 1114 2866) (Block.part data17_10 0 1174))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 1114 2866 (by decide +kernel)) (Block.ok.part holds17_10 0 1174 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_8 1003 2977) (Block.part data17_9 0 1114))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 1003 2977 (by decide +kernel)) (Block.ok.part holds17_9 0 1114 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 890 3091) (Block.part data17_8 0 1003))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 890 3091 (by decide +kernel)) (Block.ok.part holds17_8 0 1003 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 849 3131) (Block.part data17_7 0 890))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 849 3131 (by decide +kernel)) (Block.ok.part holds17_7 0 890 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 803 3178) (Block.part data17_6 0 849))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 803 3178 (by decide +kernel)) (Block.ok.part holds17_6 0 849 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 620 3360) (Block.part data17_5 0 803))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 620 3360 (by decide +kernel)) (Block.ok.part holds17_5 0 803 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 442 3538) (Block.part data17_4 0 620))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 442 3538 (by decide +kernel)) (Block.ok.part holds17_4 0 620 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 246 3735) (Block.part data17_3 0 442))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 246 3735 (by decide +kernel)) (Block.ok.part holds17_3 0 442 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 109 3871) (Block.part data17_2 0 246))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 109 3871 (by decide +kernel)) (Block.ok.part holds17_2 0 246 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 109))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 109 (by decide +kernel)))

theorem holds15_27 : Block.ok 20 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_29 3032 873) data16_30)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 3032 873 (by decide +kernel)) holds16_30)

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_28 2228 1678) (Block.part data16_29 0 3032))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 2228 1678 (by decide +kernel)) (Block.ok.part holds16_29 0 3032 (by decide +kernel)))

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_27 1582 2323) (Block.part data16_28 0 2228))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 1582 2323 (by decide +kernel)) (Block.ok.part holds16_28 0 2228 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_26 1046 2860) (Block.part data16_27 0 1582))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 1046 2860 (by decide +kernel)) (Block.ok.part holds16_27 0 1582 (by decide +kernel)))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_25 547 3358) (Block.part data16_26 0 1046))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 547 3358 (by decide +kernel)) (Block.ok.part holds16_26 0 1046 (by decide +kernel)))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_24 112 3794) (Block.part data16_25 0 547))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 112 3794 (by decide +kernel)) (Block.ok.part holds16_25 0 547 (by decide +kernel)))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_22 3694 212) (Block.add data16_23 (Block.part data16_24 0 112)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 3694 212 (by decide +kernel)) (Block.ok.add holds16_23 (Block.ok.part holds16_24 0 112 (by decide +kernel))))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_21 3427 478) (Block.part data16_22 0 3694))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 3427 478 (by decide +kernel)) (Block.ok.part holds16_22 0 3694 (by decide +kernel)))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_20 3073 833) (Block.part data16_21 0 3427))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 3073 833 (by decide +kernel)) (Block.ok.part holds16_21 0 3427 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_19 2649 1256) (Block.part data16_20 0 3073))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 2649 1256 (by decide +kernel)) (Block.ok.part holds16_20 0 3073 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_18 2346 1560) (Block.part data16_19 0 2649))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2346 1560 (by decide +kernel)) (Block.ok.part holds16_19 0 2649 (by decide +kernel)))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_17 2250 1655) (Block.part data16_18 0 2346))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 2250 1655 (by decide +kernel)) (Block.ok.part holds16_18 0 2346 (by decide +kernel)))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_16 2189 1717) (Block.part data16_17 0 2250))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 2189 1717 (by decide +kernel)) (Block.ok.part holds16_17 0 2250 (by decide +kernel)))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_15 2088 1817) (Block.part data16_16 0 2189))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 2088 1817 (by decide +kernel)) (Block.ok.part holds16_16 0 2189 (by decide +kernel)))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_14 2040 1866) (Block.part data16_15 0 2088))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2040 1866 (by decide +kernel)) (Block.ok.part holds16_15 0 2088 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_13 1798 2107) (Block.part data16_14 0 2040))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 1798 2107 (by decide +kernel)) (Block.ok.part holds16_14 0 2040 (by decide +kernel)))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_12 1390 2516) (Block.part data16_13 0 1798))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 1390 2516 (by decide +kernel)) (Block.ok.part holds16_13 0 1798 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_11 1067 2838) (Block.part data16_12 0 1390))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1067 2838 (by decide +kernel)) (Block.ok.part holds16_12 0 1390 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_10 688 3218) (Block.part data16_11 0 1067))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 688 3218 (by decide +kernel)) (Block.ok.part holds16_11 0 1067 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_9 258 3647) (Block.part data16_10 0 688))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 258 3647 (by decide +kernel)) (Block.ok.part holds16_10 0 688 (by decide +kernel)))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 3654 251) (Block.add data16_8 (Block.part data16_9 0 258)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3654 251 (by decide +kernel)) (Block.ok.add holds16_8 (Block.ok.part holds16_9 0 258 (by decide +kernel))))
