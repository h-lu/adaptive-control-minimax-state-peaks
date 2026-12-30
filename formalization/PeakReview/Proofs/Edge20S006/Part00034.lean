module

public import PeakReview.Proofs.Edge20S006.Part00027

/-! Terminal root 20. The kernel checks every transition on 165,119 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3239)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3239 (by decide +kernel))

theorem holds17_30 : Block.ok 20 data17_30 :=
  Block.pass (b := (Block.part data18_27 106 3907)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_27 106 3907 (by decide +kernel))

theorem holds17_29 : Block.ok 20 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_26 226 3787) (Block.part data18_27 0 106))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 226 3787 (by decide +kernel)) (Block.ok.part holds18_27 0 106 (by decide +kernel)))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_25 460 3552) (Block.part data18_26 0 226))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 460 3552 (by decide +kernel)) (Block.ok.part holds18_26 0 226 (by decide +kernel)))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_24 767 3246) (Block.part data18_25 0 460))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 767 3246 (by decide +kernel)) (Block.ok.part holds18_25 0 460 (by decide +kernel)))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_23 1205 2807) (Block.part data18_24 0 767))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 1205 2807 (by decide +kernel)) (Block.ok.part holds18_24 0 767 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_22 1653 2360) (Block.part data18_23 0 1205))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 1653 2360 (by decide +kernel)) (Block.ok.part holds18_23 0 1205 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_21 2187 1825) (Block.part data18_22 0 1653))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2187 1825 (by decide +kernel)) (Block.ok.part holds18_22 0 1653 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_20 2922 1091) (Block.part data18_21 0 2187))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2922 1091 (by decide +kernel)) (Block.ok.part holds18_21 0 2187 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_19 3691 322) (Block.part data18_20 0 2922))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 3691 322 (by decide +kernel)) (Block.ok.part holds18_20 0 2922 (by decide +kernel)))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.part data18_19 476 3215)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_19 476 3215 (by decide +kernel))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_18 1473 2539) (Block.part data18_19 0 476))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 1473 2539 (by decide +kernel)) (Block.ok.part holds18_19 0 476 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_17 2339 1674) (Block.part data18_18 0 1473))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2339 1674 (by decide +kernel)) (Block.ok.part holds18_18 0 1473 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_16 3050 962) (Block.part data18_17 0 2339))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 3050 962 (by decide +kernel)) (Block.ok.part holds18_17 0 2339 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_15 3496 517) (Block.part data18_16 0 3050))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3496 517 (by decide +kernel)) (Block.ok.part holds18_16 0 3050 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_14 3877 135) (Block.part data18_15 0 3496))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3877 135 (by decide +kernel)) (Block.ok.part holds18_15 0 3496 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.part data18_14 63 3814)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_14 63 3814 (by decide +kernel))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_13 141 3872) (Block.part data18_14 0 63))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 141 3872 (by decide +kernel)) (Block.ok.part holds18_14 0 63 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_12 228 3785) (Block.part data18_13 0 141))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 228 3785 (by decide +kernel)) (Block.ok.part holds18_13 0 141 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_11 295 3717) (Block.part data18_12 0 228))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 295 3717 (by decide +kernel)) (Block.ok.part holds18_12 0 228 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_10 510 3503) (Block.part data18_11 0 295))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 510 3503 (by decide +kernel)) (Block.ok.part holds18_11 0 295 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_9 745 3267) (Block.part data18_10 0 510))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 745 3267 (by decide +kernel)) (Block.ok.part holds18_10 0 510 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_8 959 3054) (Block.part data18_9 0 745))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 959 3054 (by decide +kernel)) (Block.ok.part holds18_9 0 745 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_7 1079 2933) (Block.part data18_8 0 959))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1079 2933 (by decide +kernel)) (Block.ok.part holds18_8 0 959 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 1320 2693) (Block.part data18_7 0 1079))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1320 2693 (by decide +kernel)) (Block.ok.part holds18_7 0 1079 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 1588 2425) (Block.part data18_6 0 1320))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 1588 2425 (by decide +kernel)) (Block.ok.part holds18_6 0 1320 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 1840 2172) (Block.part data18_5 0 1588))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 1840 2172 (by decide +kernel)) (Block.ok.part holds18_5 0 1588 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 2122 1891) (Block.part data18_4 0 1840))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2122 1891 (by decide +kernel)) (Block.ok.part holds18_4 0 1840 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 2468 1544) (Block.part data18_3 0 2122))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2468 1544 (by decide +kernel)) (Block.ok.part holds18_3 0 2122 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 2796 1217) (Block.part data18_2 0 2468))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2796 1217 (by decide +kernel)) (Block.ok.part holds18_2 0 2468 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3224 788) (Block.part data18_1 0 2796))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3224 788 (by decide +kernel)) (Block.ok.part holds18_1 0 2796 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3224)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3224 (by decide +kernel))

theorem holds16_29 : Block.ok 20 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_29 3803 128) data17_30)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 3803 128 (by decide +kernel)) holds17_30)

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_28 3563 368) (Block.part data17_29 0 3803))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 3563 368 (by decide +kernel)) (Block.ok.part holds17_29 0 3803 (by decide +kernel)))

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_27 3371 559) (Block.part data17_28 0 3563))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 3371 559 (by decide +kernel)) (Block.ok.part holds17_28 0 3563 (by decide +kernel)))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_26 3272 659) (Block.part data17_27 0 3371))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 3272 659 (by decide +kernel)) (Block.ok.part holds17_27 0 3371 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_25 3308 623) (Block.part data17_26 0 3272))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 3308 623 (by decide +kernel)) (Block.ok.part holds17_26 0 3272 (by decide +kernel)))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_24 3235 695) (Block.part data17_25 0 3308))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 3235 695 (by decide +kernel)) (Block.ok.part holds17_25 0 3308 (by decide +kernel)))

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_23 3131 800) (Block.part data17_24 0 3235))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3131 800 (by decide +kernel)) (Block.ok.part holds17_24 0 3235 (by decide +kernel)))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_22 3004 927) (Block.part data17_23 0 3131))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 3004 927 (by decide +kernel)) (Block.ok.part holds17_23 0 3131 (by decide +kernel)))

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_21 2981 949) (Block.part data17_22 0 3004))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 2981 949 (by decide +kernel)) (Block.ok.part holds17_22 0 3004 (by decide +kernel)))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_20 3145 786) (Block.part data17_21 0 2981))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 3145 786 (by decide +kernel)) (Block.ok.part holds17_21 0 2981 (by decide +kernel)))
