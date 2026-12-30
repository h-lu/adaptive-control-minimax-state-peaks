module

public import PeakReview.Proofs.Edge16S095.Part00076

/-! Terminal root 16. The kernel checks every transition on 168,235 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 2423 1536) (Block.add data16_14 (Block.part data16_15 0 37)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2423 1536 (by decide +kernel)) (Block.ok.add holds16_14 (Block.ok.part holds16_15 0 37 (by decide +kernel))))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 985 2973) (Block.part data16_13 0 2423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 985 2973 (by decide +kernel)) (Block.ok.part holds16_13 0 2423 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 3301 657) (Block.add data16_11 (Block.part data16_12 0 985)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 3301 657 (by decide +kernel)) (Block.ok.add holds16_11 (Block.ok.part holds16_12 0 985 (by decide +kernel))))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 1808 2151) (Block.part data16_10 0 3301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1808 2151 (by decide +kernel)) (Block.ok.part holds16_10 0 3301 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 258 3700) (Block.part data16_9 0 1808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 258 3700 (by decide +kernel)) (Block.ok.part holds16_9 0 1808 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 2690 1269) (Block.add data16_7 (Block.part data16_8 0 258)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2690 1269 (by decide +kernel)) (Block.ok.add holds16_7 (Block.ok.part holds16_8 0 258 (by decide +kernel))))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 1172 2786) (Block.part data16_6 0 2690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1172 2786 (by decide +kernel)) (Block.ok.part holds16_6 0 2690 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 3744 215) (Block.add data16_4 (Block.part data16_5 0 1172)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3744 215 (by decide +kernel)) (Block.ok.add holds16_4 (Block.ok.part holds16_5 0 1172 (by decide +kernel))))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2363 1595) (Block.part data16_3 0 3744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2363 1595 (by decide +kernel)) (Block.ok.part holds16_3 0 3744 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1037 2921) (Block.part data16_2 0 2363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1037 2921 (by decide +kernel)) (Block.ok.part holds16_2 0 2363 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1037 (by decide +kernel)))

theorem holds14_18 : Block.ok 16 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_24 2394 1616) data15_25)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 2394 1616 (by decide +kernel)) holds15_25)

theorem holds14_17 : Block.ok 16 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_23 771 3239) (Block.part data15_24 0 2394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 771 3239 (by decide +kernel)) (Block.ok.part holds15_24 0 2394 (by decide +kernel)))

theorem holds14_16 : Block.ok 16 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_21 3200 810) (Block.add data15_22 (Block.part data15_23 0 771)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 3200 810 (by decide +kernel)) (Block.ok.add holds15_22 (Block.ok.part holds15_23 0 771 (by decide +kernel))))

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_20 1629 2381) (Block.part data15_21 0 3200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 1629 2381 (by decide +kernel)) (Block.ok.part holds15_21 0 3200 (by decide +kernel)))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_19 41 3969) (Block.part data15_20 0 1629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 41 3969 (by decide +kernel)) (Block.ok.part holds15_20 0 1629 (by decide +kernel)))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_17 2373 1636) (Block.add data15_18 (Block.part data15_19 0 41)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 2373 1636 (by decide +kernel)) (Block.ok.add holds15_18 (Block.ok.part holds15_19 0 41 (by decide +kernel))))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_16 907 3103) (Block.part data15_17 0 2373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 907 3103 (by decide +kernel)) (Block.ok.part holds15_17 0 2373 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_14 3297 713) (Block.add data15_15 (Block.part data15_16 0 907)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 3297 713 (by decide +kernel)) (Block.ok.add holds15_15 (Block.ok.part holds15_16 0 907 (by decide +kernel))))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 1709 2301) (Block.part data15_14 0 3297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 1709 2301 (by decide +kernel)) (Block.ok.part holds15_14 0 3297 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_12 239 3771) (Block.part data15_13 0 1709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 239 3771 (by decide +kernel)) (Block.ok.part holds15_13 0 1709 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 2775 1235) (Block.add data15_11 (Block.part data15_12 0 239)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 2775 1235 (by decide +kernel)) (Block.ok.add holds15_11 (Block.ok.part holds15_12 0 239 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 1166 2844) (Block.part data15_10 0 2775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 1166 2844 (by decide +kernel)) (Block.ok.part holds15_10 0 2775 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 3662 348) (Block.add data15_8 (Block.part data15_9 0 1166)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 3662 348 (by decide +kernel)) (Block.ok.add holds15_8 (Block.ok.part holds15_9 0 1166 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 2396 1614) (Block.part data15_7 0 3662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 2396 1614 (by decide +kernel)) (Block.ok.part holds15_7 0 3662 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 1005 3005) (Block.part data15_6 0 2396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 1005 3005 (by decide +kernel)) (Block.ok.part holds15_6 0 2396 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3603 407) (Block.add data15_4 (Block.part data15_5 0 1005)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3603 407 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 1005 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2329 1681) (Block.part data15_3 0 3603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2329 1681 (by decide +kernel)) (Block.ok.part holds15_3 0 3603 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 999 3011) (Block.part data15_2 0 2329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 999 3011 (by decide +kernel)) (Block.ok.part holds15_2 0 2329 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 999 (by decide +kernel)))

theorem holds13_13 : Block.ok 16 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_17 2509 1493) data14_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 2509 1493 (by decide +kernel)) holds14_18)

theorem holds13_12 : Block.ok 16 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_16 995 3007) (Block.part data14_17 0 2509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 995 3007 (by decide +kernel)) (Block.ok.part holds14_17 0 2509 (by decide +kernel)))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_14 3496 506) (Block.add data14_15 (Block.part data14_16 0 995)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 3496 506 (by decide +kernel)) (Block.ok.add holds14_15 (Block.ok.part holds14_16 0 995 (by decide +kernel))))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_13 1935 2067) (Block.part data14_14 0 3496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 1935 2067 (by decide +kernel)) (Block.ok.part holds14_14 0 3496 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_12 398 3604) (Block.part data14_13 0 1935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 398 3604 (by decide +kernel)) (Block.ok.part holds14_13 0 1935 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 2889 1113) (Block.add data14_11 (Block.part data14_12 0 398)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 2889 1113 (by decide +kernel)) (Block.ok.add holds14_11 (Block.ok.part holds14_12 0 398 (by decide +kernel))))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 1416 2587) (Block.part data14_10 0 2889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 1416 2587 (by decide +kernel)) (Block.ok.part holds14_10 0 2889 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 3799 203) (Block.add data14_8 (Block.part data14_9 0 1416)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 3799 203 (by decide +kernel)) (Block.ok.add holds14_8 (Block.ok.part holds14_9 0 1416 (by decide +kernel))))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 2250 1752) (Block.part data14_7 0 3799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 2250 1752 (by decide +kernel)) (Block.ok.part holds14_7 0 3799 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 812 3190) (Block.part data14_6 0 2250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 812 3190 (by decide +kernel)) (Block.ok.part holds14_6 0 2250 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 3467 535) (Block.add data14_4 (Block.part data14_5 0 812)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 3467 535 (by decide +kernel)) (Block.ok.add holds14_4 (Block.ok.part holds14_5 0 812 (by decide +kernel))))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2115 1887) (Block.part data14_3 0 3467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2115 1887 (by decide +kernel)) (Block.ok.part holds14_3 0 3467 (by decide +kernel)))
