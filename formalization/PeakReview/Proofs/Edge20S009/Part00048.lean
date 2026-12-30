module

public import PeakReview.Proofs.Edge20S009.Part00041

/-! Terminal root 20. The kernel checks every transition on 166,008 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 706 3299) (Block.part data17_4 0 1075))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 706 3299 (by decide +kernel)) (Block.ok.part holds17_4 0 1075 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 535 3470) (Block.part data17_3 0 706))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 535 3470 (by decide +kernel)) (Block.ok.part holds17_3 0 706 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 316 3689) (Block.part data17_2 0 535))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 316 3689 (by decide +kernel)) (Block.ok.part holds17_2 0 535 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 316))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 316 (by decide +kernel)))

theorem holds15_35 : Block.ok 20 data15_35 :=
  Block.pass (b := (Block.add (Block.part data16_39 3267 746) data16_40)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_39 3267 746 (by decide +kernel)) holds16_40)

theorem holds15_34 : Block.ok 20 data15_34 :=
  Block.pass (b := (Block.add (Block.part data16_38 2670 1342) (Block.part data16_39 0 3267))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_38 2670 1342 (by decide +kernel)) (Block.ok.part holds16_39 0 3267 (by decide +kernel)))

theorem holds15_33 : Block.ok 20 data15_33 :=
  Block.pass (b := (Block.add (Block.part data16_37 2076 1937) (Block.part data16_38 0 2670))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_37 2076 1937 (by decide +kernel)) (Block.ok.part holds16_38 0 2670 (by decide +kernel)))

theorem holds15_32 : Block.ok 20 data15_32 :=
  Block.pass (b := (Block.add (Block.part data16_36 1392 2620) (Block.part data16_37 0 2076))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_36 1392 2620 (by decide +kernel)) (Block.ok.part holds16_37 0 2076 (by decide +kernel)))

theorem holds15_31 : Block.ok 20 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_35 760 3253) (Block.part data16_36 0 1392))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 760 3253 (by decide +kernel)) (Block.ok.part holds16_36 0 1392 (by decide +kernel)))

theorem holds15_30 : Block.ok 20 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_34 275 3737) (Block.part data16_35 0 760))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_34 275 3737 (by decide +kernel)) (Block.ok.part holds16_35 0 760 (by decide +kernel)))

theorem holds15_29 : Block.ok 20 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_32 3718 294) (Block.add data16_33 (Block.part data16_34 0 275)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 3718 294 (by decide +kernel)) (Block.ok.add holds16_33 (Block.ok.part holds16_34 0 275 (by decide +kernel))))

theorem holds15_28 : Block.ok 20 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_31 3105 908) (Block.part data16_32 0 3718))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 3105 908 (by decide +kernel)) (Block.ok.part holds16_32 0 3718 (by decide +kernel)))

theorem holds15_27 : Block.ok 20 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_30 2533 1479) (Block.part data16_31 0 3105))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 2533 1479 (by decide +kernel)) (Block.ok.part holds16_31 0 3105 (by decide +kernel)))

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_29 1986 2027) (Block.part data16_30 0 2533))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 1986 2027 (by decide +kernel)) (Block.ok.part holds16_30 0 2533 (by decide +kernel)))

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_28 1420 2592) (Block.part data16_29 0 1986))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 1420 2592 (by decide +kernel)) (Block.ok.part holds16_29 0 1986 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_27 903 3110) (Block.part data16_28 0 1420))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 903 3110 (by decide +kernel)) (Block.ok.part holds16_28 0 1420 (by decide +kernel)))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_26 307 3705) (Block.part data16_27 0 903))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 307 3705 (by decide +kernel)) (Block.ok.part holds16_27 0 903 (by decide +kernel)))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_24 3653 359) (Block.add data16_25 (Block.part data16_26 0 307)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 3653 359 (by decide +kernel)) (Block.ok.add holds16_25 (Block.ok.part holds16_26 0 307 (by decide +kernel))))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_23 2996 1017) (Block.part data16_24 0 3653))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 2996 1017 (by decide +kernel)) (Block.ok.part holds16_24 0 3653 (by decide +kernel)))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_22 2436 1576) (Block.part data16_23 0 2996))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 2436 1576 (by decide +kernel)) (Block.ok.part holds16_23 0 2996 (by decide +kernel)))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_21 1871 2142) (Block.part data16_22 0 2436))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 1871 2142 (by decide +kernel)) (Block.ok.part holds16_22 0 2436 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_20 1339 2673) (Block.part data16_21 0 1871))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 1339 2673 (by decide +kernel)) (Block.ok.part holds16_21 0 1871 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_19 978 3035) (Block.part data16_20 0 1339))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 978 3035 (by decide +kernel)) (Block.ok.part holds16_20 0 1339 (by decide +kernel)))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_18 759 3253) (Block.part data16_19 0 978))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 759 3253 (by decide +kernel)) (Block.ok.part holds16_19 0 978 (by decide +kernel)))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_17 488 3525) (Block.part data16_18 0 759))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 488 3525 (by decide +kernel)) (Block.ok.part holds16_18 0 759 (by decide +kernel)))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_16 103 3909) (Block.part data16_17 0 488))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 103 3909 (by decide +kernel)) (Block.ok.part holds16_17 0 488 (by decide +kernel)))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_14 3654 358) (Block.add data16_15 (Block.part data16_16 0 103)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 3654 358 (by decide +kernel)) (Block.ok.add holds16_15 (Block.ok.part holds16_16 0 103 (by decide +kernel))))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_13 3178 835) (Block.part data16_14 0 3654))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 3178 835 (by decide +kernel)) (Block.ok.part holds16_14 0 3654 (by decide +kernel)))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_12 2604 1408) (Block.part data16_13 0 3178))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 2604 1408 (by decide +kernel)) (Block.ok.part holds16_13 0 3178 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_11 1971 2042) (Block.part data16_12 0 2604))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1971 2042 (by decide +kernel)) (Block.ok.part holds16_12 0 2604 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_10 1192 2820) (Block.part data16_11 0 1971))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1192 2820 (by decide +kernel)) (Block.ok.part holds16_11 0 1971 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_9 509 3504) (Block.part data16_10 0 1192))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 509 3504 (by decide +kernel)) (Block.ok.part holds16_10 0 1192 (by decide +kernel)))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 3890 123) (Block.add data16_8 (Block.part data16_9 0 509)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3890 123 (by decide +kernel)) (Block.ok.add holds16_8 (Block.ok.part holds16_9 0 509 (by decide +kernel))))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 3263 749) (Block.part data16_7 0 3890))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 3263 749 (by decide +kernel)) (Block.ok.part holds16_7 0 3890 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 2576 1437) (Block.part data16_6 0 3263))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2576 1437 (by decide +kernel)) (Block.ok.part holds16_6 0 3263 (by decide +kernel)))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 1877 2135) (Block.part data16_5 0 2576))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1877 2135 (by decide +kernel)) (Block.ok.part holds16_5 0 2576 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 1276 2737) (Block.part data16_4 0 1877))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 1276 2737 (by decide +kernel)) (Block.ok.part holds16_4 0 1877 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 756 3256) (Block.part data16_3 0 1276))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 756 3256 (by decide +kernel)) (Block.ok.part holds16_3 0 1276 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 402 3611) (Block.part data16_2 0 756))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 402 3611 (by decide +kernel)) (Block.ok.part holds16_2 0 756 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 402))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 402 (by decide +kernel)))

theorem holds14_28 : Block.ok 20 data14_28 :=
  Block.pass (b := (Block.add (Block.part data15_34 2811 1136) data15_35)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_34 2811 1136 (by decide +kernel)) holds15_35)

theorem holds14_27 : Block.ok 20 data14_27 :=
  Block.pass (b := (Block.add (Block.part data15_33 1809 2138) (Block.part data15_34 0 2811))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_33 1809 2138 (by decide +kernel)) (Block.ok.part holds15_34 0 2811 (by decide +kernel)))
