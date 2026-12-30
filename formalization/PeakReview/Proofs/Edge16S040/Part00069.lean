module

public import PeakReview.Proofs.Edge16S040.Part00062

/-! Terminal root 16. The kernel checks every transition on 163,538 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S040
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_23 3745 272) (Block.add data16_24 (Block.part data16_25 0 819)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 3745 272 (by decide +kernel)) (Block.ok.add holds16_24 (Block.ok.part holds16_25 0 819 (by decide +kernel))))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_22 2632 1385) (Block.part data16_23 0 3745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 2632 1385 (by decide +kernel)) (Block.ok.part holds16_23 0 3745 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_21 1447 2570) (Block.part data16_22 0 2632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 1447 2570 (by decide +kernel)) (Block.ok.part holds16_22 0 2632 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_20 167 3850) (Block.part data16_21 0 1447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 167 3850 (by decide +kernel)) (Block.ok.part holds16_21 0 1447 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_18 2907 1110) (Block.add data16_19 (Block.part data16_20 0 167)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2907 1110 (by decide +kernel)) (Block.ok.add holds16_19 (Block.ok.part holds16_20 0 167 (by decide +kernel))))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 1661 2356) (Block.part data16_18 0 2907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 1661 2356 (by decide +kernel)) (Block.ok.part holds16_18 0 2907 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_16 421 3596) (Block.part data16_17 0 1661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 421 3596 (by decide +kernel)) (Block.ok.part holds16_17 0 1661 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 3173 843) (Block.add data16_15 (Block.part data16_16 0 421)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 3173 843 (by decide +kernel)) (Block.ok.add holds16_15 (Block.ok.part holds16_16 0 421 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 1872 2145) (Block.part data16_14 0 3173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 1872 2145 (by decide +kernel)) (Block.ok.part holds16_14 0 3173 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 523 3494) (Block.part data16_13 0 1872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 523 3494 (by decide +kernel)) (Block.ok.part holds16_13 0 1872 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 3050 967) (Block.add data16_11 (Block.part data16_12 0 523)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 3050 967 (by decide +kernel)) (Block.ok.add holds16_11 (Block.ok.part holds16_12 0 523 (by decide +kernel))))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 1782 2235) (Block.part data16_10 0 3050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1782 2235 (by decide +kernel)) (Block.ok.part holds16_10 0 3050 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 385 3632) (Block.part data16_9 0 1782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 385 3632 (by decide +kernel)) (Block.ok.part holds16_9 0 1782 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 2936 1081) (Block.add data16_7 (Block.part data16_8 0 385)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2936 1081 (by decide +kernel)) (Block.ok.add holds16_7 (Block.ok.part holds16_8 0 385 (by decide +kernel))))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 1477 2540) (Block.part data16_6 0 2936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1477 2540 (by decide +kernel)) (Block.ok.part holds16_6 0 2936 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 22 3995) (Block.part data16_5 0 1477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 22 3995 (by decide +kernel)) (Block.ok.part holds16_5 0 1477 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2625 1392) (Block.add data16_3 (Block.part data16_4 0 22)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2625 1392 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 22 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1294 2723) (Block.part data16_2 0 2625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1294 2723 (by decide +kernel)) (Block.ok.part holds16_2 0 2625 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1294 (by decide +kernel)))

theorem holds14_16 : Block.ok 16 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_20 3143 819) data15_21)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 3143 819 (by decide +kernel)) holds15_21)

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_19 2158 1805) (Block.part data15_20 0 3143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 2158 1805 (by decide +kernel)) (Block.ok.part holds15_20 0 3143 (by decide +kernel)))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_18 1104 2858) (Block.part data15_19 0 2158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 1104 2858 (by decide +kernel)) (Block.ok.part holds15_19 0 2158 (by decide +kernel)))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_16 3878 84) (Block.add data15_17 (Block.part data15_18 0 1104)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 3878 84 (by decide +kernel)) (Block.ok.add holds15_17 (Block.ok.part holds15_18 0 1104 (by decide +kernel))))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_15 2803 1160) (Block.part data15_16 0 3878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 2803 1160 (by decide +kernel)) (Block.ok.part holds15_16 0 3878 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_14 1653 2309) (Block.part data15_15 0 2803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 1653 2309 (by decide +kernel)) (Block.ok.part holds15_15 0 2803 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 473 3490) (Block.part data15_14 0 1653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 473 3490 (by decide +kernel)) (Block.ok.part holds15_14 0 1653 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 3338 624) (Block.add data15_12 (Block.part data15_13 0 473)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 3338 624 (by decide +kernel)) (Block.ok.add holds15_12 (Block.ok.part holds15_13 0 473 (by decide +kernel))))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 2231 1732) (Block.part data15_11 0 3338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 2231 1732 (by decide +kernel)) (Block.ok.part holds15_11 0 3338 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 1015 2947) (Block.part data15_10 0 2231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 1015 2947 (by decide +kernel)) (Block.ok.part holds15_10 0 2231 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 3718 244) (Block.add data15_8 (Block.part data15_9 0 1015)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 3718 244 (by decide +kernel)) (Block.ok.add holds15_8 (Block.ok.part holds15_9 0 1015 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 2478 1485) (Block.part data15_7 0 3718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 2478 1485 (by decide +kernel)) (Block.ok.part holds15_7 0 3718 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 1240 2722) (Block.part data15_6 0 2478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 1240 2722 (by decide +kernel)) (Block.ok.part holds15_6 0 2478 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3951 11) (Block.add data15_4 (Block.part data15_5 0 1240)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3951 11 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 1240 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2714 1249) (Block.part data15_3 0 3951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2714 1249 (by decide +kernel)) (Block.ok.part holds15_3 0 3951 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1446 2516) (Block.part data15_2 0 2714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1446 2516 (by decide +kernel)) (Block.ok.part holds15_2 0 2714 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1446 (by decide +kernel)))

theorem holds13_12 : Block.ok 16 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_15 2941 859) data14_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 2941 859 (by decide +kernel)) holds14_16)

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_14 2105 1694) (Block.part data14_15 0 2941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 2105 1694 (by decide +kernel)) (Block.ok.part holds14_15 0 2941 (by decide +kernel)))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_13 1035 2765) (Block.part data14_14 0 2105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 1035 2765 (by decide +kernel)) (Block.ok.part holds14_14 0 2105 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 3734 66) (Block.add data14_12 (Block.part data14_13 0 1035)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 3734 66 (by decide +kernel)) (Block.ok.add holds14_12 (Block.ok.part holds14_13 0 1035 (by decide +kernel))))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 2551 1248) (Block.part data14_11 0 3734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 2551 1248 (by decide +kernel)) (Block.ok.part holds14_11 0 3734 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 1304 2496) (Block.part data14_10 0 2551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 1304 2496 (by decide +kernel)) (Block.ok.part holds14_10 0 2551 (by decide +kernel)))
