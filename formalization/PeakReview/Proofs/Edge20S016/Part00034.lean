module

public import PeakReview.Proofs.Edge20S016.Part00027

/-! Terminal root 20. The kernel checks every transition on 168,816 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_41 : Block.ok 20 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_42 15 3997) (Block.part data18_43 0 171))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 15 3997 (by decide +kernel)) (Block.ok.part holds18_43 0 171 (by decide +kernel)))

theorem holds17_40 : Block.ok 20 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_41 155 3858) (Block.part data18_42 0 15))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 155 3858 (by decide +kernel)) (Block.ok.part holds18_42 0 15 (by decide +kernel)))

theorem holds17_39 : Block.ok 20 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_40 419 3593) (Block.part data18_41 0 155))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 419 3593 (by decide +kernel)) (Block.ok.part holds18_41 0 155 (by decide +kernel)))

theorem holds17_38 : Block.ok 20 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_39 644 3368) (Block.part data18_40 0 419))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 644 3368 (by decide +kernel)) (Block.ok.part holds18_40 0 419 (by decide +kernel)))

theorem holds17_37 : Block.ok 20 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_38 855 3157) (Block.part data18_39 0 644))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 855 3157 (by decide +kernel)) (Block.ok.part holds18_39 0 644 (by decide +kernel)))

theorem holds17_36 : Block.ok 20 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_37 997 3015) (Block.part data18_38 0 855))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 997 3015 (by decide +kernel)) (Block.ok.part holds18_38 0 855 (by decide +kernel)))

theorem holds17_35 : Block.ok 20 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_36 1037 2975) (Block.part data18_37 0 997))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 1037 2975 (by decide +kernel)) (Block.ok.part holds18_37 0 997 (by decide +kernel)))

theorem holds17_34 : Block.ok 20 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_35 1086 2927) (Block.part data18_36 0 1037))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 1086 2927 (by decide +kernel)) (Block.ok.part holds18_36 0 1037 (by decide +kernel)))

theorem holds17_33 : Block.ok 20 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_34 1161 2851) (Block.part data18_35 0 1086))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 1161 2851 (by decide +kernel)) (Block.ok.part holds18_35 0 1086 (by decide +kernel)))

theorem holds17_32 : Block.ok 20 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_33 1200 2812) (Block.part data18_34 0 1161))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 1200 2812 (by decide +kernel)) (Block.ok.part holds18_34 0 1161 (by decide +kernel)))

theorem holds17_31 : Block.ok 20 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_32 1252 2760) (Block.part data18_33 0 1200))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 1252 2760 (by decide +kernel)) (Block.ok.part holds18_33 0 1200 (by decide +kernel)))

theorem holds17_30 : Block.ok 20 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_31 1306 2706) (Block.part data18_32 0 1252))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 1306 2706 (by decide +kernel)) (Block.ok.part holds18_32 0 1252 (by decide +kernel)))

theorem holds17_29 : Block.ok 20 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_30 1257 2755) (Block.part data18_31 0 1306))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 1257 2755 (by decide +kernel)) (Block.ok.part holds18_31 0 1306 (by decide +kernel)))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_29 1090 2923) (Block.part data18_30 0 1257))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 1090 2923 (by decide +kernel)) (Block.ok.part holds18_30 0 1257 (by decide +kernel)))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_28 962 3050) (Block.part data18_29 0 1090))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 962 3050 (by decide +kernel)) (Block.ok.part holds18_29 0 1090 (by decide +kernel)))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_27 801 3211) (Block.part data18_28 0 962))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 801 3211 (by decide +kernel)) (Block.ok.part holds18_28 0 962 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_26 545 3467) (Block.part data18_27 0 801))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 545 3467 (by decide +kernel)) (Block.ok.part holds18_27 0 801 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_25 359 3653) (Block.part data18_26 0 545))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 359 3653 (by decide +kernel)) (Block.ok.part holds18_26 0 545 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_24 101 3911) (Block.part data18_25 0 359))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 101 3911 (by decide +kernel)) (Block.ok.part holds18_25 0 359 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_22 3861 151) (Block.add data18_23 (Block.part data18_24 0 101)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 3861 151 (by decide +kernel)) (Block.ok.add holds18_23 (Block.ok.part holds18_24 0 101 (by decide +kernel))))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_21 3645 367) (Block.part data18_22 0 3861))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 3645 367 (by decide +kernel)) (Block.ok.part holds18_22 0 3861 (by decide +kernel)))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_20 3434 578) (Block.part data18_21 0 3645))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 3434 578 (by decide +kernel)) (Block.ok.part holds18_21 0 3645 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_19 3320 692) (Block.part data18_20 0 3434))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 3320 692 (by decide +kernel)) (Block.ok.part holds18_20 0 3434 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_18 3062 950) (Block.part data18_19 0 3320))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3062 950 (by decide +kernel)) (Block.ok.part holds18_19 0 3320 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_17 2900 1113) (Block.part data18_18 0 3062))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2900 1113 (by decide +kernel)) (Block.ok.part holds18_18 0 3062 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_16 2818 1194) (Block.part data18_17 0 2900))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 2818 1194 (by decide +kernel)) (Block.ok.part holds18_17 0 2900 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_15 2600 1412) (Block.part data18_16 0 2818))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 2600 1412 (by decide +kernel)) (Block.ok.part holds18_16 0 2818 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_14 2249 1763) (Block.part data18_15 0 2600))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 2249 1763 (by decide +kernel)) (Block.ok.part holds18_15 0 2600 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_13 1908 2104) (Block.part data18_14 0 2249))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 1908 2104 (by decide +kernel)) (Block.ok.part holds18_14 0 2249 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_12 1435 2577) (Block.part data18_13 0 1908))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1435 2577 (by decide +kernel)) (Block.ok.part holds18_13 0 1908 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_11 1036 2977) (Block.part data18_12 0 1435))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1036 2977 (by decide +kernel)) (Block.ok.part holds18_12 0 1435 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_10 697 3315) (Block.part data18_11 0 1036))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 697 3315 (by decide +kernel)) (Block.ok.part holds18_11 0 1036 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_9 515 3497) (Block.part data18_10 0 697))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 515 3497 (by decide +kernel)) (Block.ok.part holds18_10 0 697 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_8 427 3585) (Block.part data18_9 0 515))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 427 3585 (by decide +kernel)) (Block.ok.part holds18_9 0 515 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 375 3637) (Block.part data18_8 0 427))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 375 3637 (by decide +kernel)) (Block.ok.part holds18_8 0 427 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 275 3737) (Block.part data18_7 0 375))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 275 3737 (by decide +kernel)) (Block.ok.part holds18_7 0 375 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 152 3861) (Block.part data18_6 0 275))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 152 3861 (by decide +kernel)) (Block.ok.part holds18_6 0 275 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 93 3919) (Block.part data18_5 0 152))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 93 3919 (by decide +kernel)) (Block.ok.part holds18_5 0 152 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 70 3942) (Block.part data18_4 0 93))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 70 3942 (by decide +kernel)) (Block.ok.part holds18_4 0 93 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 4 4008) (Block.part data18_3 0 70))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 4 4008 (by decide +kernel)) (Block.ok.part holds18_3 0 70 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3901 111) (Block.add data18_1 (Block.part data18_2 0 4)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3901 111 (by decide +kernel)) (Block.ok.add holds18_1 (Block.ok.part holds18_2 0 4 (by decide +kernel))))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3901)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3901 (by decide +kernel))
