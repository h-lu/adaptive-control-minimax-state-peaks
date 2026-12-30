module

public import PeakReview.Proofs.Edge20S010.Part00041

/-! Terminal root 20. The kernel checks every transition on 167,701 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_12 36 3963) (Block.part data17_13 0 140))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 36 3963 (by decide +kernel)) (Block.ok.part holds17_13 0 140 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_10 3847 152) (Block.add data17_11 (Block.part data17_12 0 36)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 3847 152 (by decide +kernel)) (Block.ok.add holds17_11 (Block.ok.part holds17_12 0 36 (by decide +kernel))))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_9 3675 323) (Block.part data17_10 0 3847))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3675 323 (by decide +kernel)) (Block.ok.part holds17_10 0 3847 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_8 3347 652) (Block.part data17_9 0 3675))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3347 652 (by decide +kernel)) (Block.ok.part holds17_9 0 3675 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 3025 973) (Block.part data17_8 0 3347))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3025 973 (by decide +kernel)) (Block.ok.part holds17_8 0 3347 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 2726 1273) (Block.part data17_7 0 3025))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2726 1273 (by decide +kernel)) (Block.ok.part holds17_7 0 3025 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 2352 1646) (Block.part data17_6 0 2726))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2352 1646 (by decide +kernel)) (Block.ok.part holds17_6 0 2726 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 1919 2080) (Block.part data17_5 0 2352))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 1919 2080 (by decide +kernel)) (Block.ok.part holds17_5 0 2352 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 1501 2497) (Block.part data17_4 0 1919))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 1501 2497 (by decide +kernel)) (Block.ok.part holds17_4 0 1919 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 1064 2935) (Block.part data17_3 0 1501))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 1064 2935 (by decide +kernel)) (Block.ok.part holds17_3 0 1501 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 447 3551) (Block.part data17_2 0 1064))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 447 3551 (by decide +kernel)) (Block.ok.part holds17_2 0 1064 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 447))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 447 (by decide +kernel)))

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_30 3113 874) data16_31)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 3113 874 (by decide +kernel)) holds16_31)

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_29 2310 1677) (Block.part data16_30 0 3113))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 2310 1677 (by decide +kernel)) (Block.ok.part holds16_30 0 3113 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_28 1541 2446) (Block.part data16_29 0 2310))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 1541 2446 (by decide +kernel)) (Block.ok.part holds16_29 0 2310 (by decide +kernel)))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_27 668 3319) (Block.part data16_28 0 1541))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 668 3319 (by decide +kernel)) (Block.ok.part holds16_28 0 1541 (by decide +kernel)))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_25 3849 138) (Block.add data16_26 (Block.part data16_27 0 668)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 3849 138 (by decide +kernel)) (Block.ok.add holds16_26 (Block.ok.part holds16_27 0 668 (by decide +kernel))))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_24 2970 1017) (Block.part data16_25 0 3849))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 2970 1017 (by decide +kernel)) (Block.ok.part holds16_25 0 3849 (by decide +kernel)))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_23 2091 1896) (Block.part data16_24 0 2970))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 2091 1896 (by decide +kernel)) (Block.ok.part holds16_24 0 2970 (by decide +kernel)))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_22 1229 2758) (Block.part data16_23 0 2091))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 1229 2758 (by decide +kernel)) (Block.ok.part holds16_23 0 2091 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_21 401 3585) (Block.part data16_22 0 1229))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 401 3585 (by decide +kernel)) (Block.ok.part holds16_22 0 1229 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_19 3595 392) (Block.add data16_20 (Block.part data16_21 0 401)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 3595 392 (by decide +kernel)) (Block.ok.add holds16_20 (Block.ok.part holds16_21 0 401 (by decide +kernel))))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_18 2939 1048) (Block.part data16_19 0 3595))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2939 1048 (by decide +kernel)) (Block.ok.part holds16_19 0 3595 (by decide +kernel)))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_17 2220 1767) (Block.part data16_18 0 2939))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 2220 1767 (by decide +kernel)) (Block.ok.part holds16_18 0 2939 (by decide +kernel)))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_16 1363 2624) (Block.part data16_17 0 2220))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 1363 2624 (by decide +kernel)) (Block.ok.part holds16_17 0 2220 (by decide +kernel)))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_15 356 3631) (Block.part data16_16 0 1363))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 356 3631 (by decide +kernel)) (Block.ok.part holds16_16 0 1363 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_13 3495 492) (Block.add data16_14 (Block.part data16_15 0 356)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 3495 492 (by decide +kernel)) (Block.ok.add holds16_14 (Block.ok.part holds16_15 0 356 (by decide +kernel))))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_12 2700 1287) (Block.part data16_13 0 3495))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 2700 1287 (by decide +kernel)) (Block.ok.part holds16_13 0 3495 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_11 2210 1777) (Block.part data16_12 0 2700))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 2210 1777 (by decide +kernel)) (Block.ok.part holds16_12 0 2700 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_10 1652 2334) (Block.part data16_11 0 2210))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1652 2334 (by decide +kernel)) (Block.ok.part holds16_11 0 2210 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_9 1124 2863) (Block.part data16_10 0 1652))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1124 2863 (by decide +kernel)) (Block.ok.part holds16_10 0 1652 (by decide +kernel)))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_8 531 3456) (Block.part data16_9 0 1124))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 531 3456 (by decide +kernel)) (Block.ok.part holds16_9 0 1124 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 9 3978) (Block.part data16_8 0 531))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 9 3978 (by decide +kernel)) (Block.ok.part holds16_8 0 531 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 3433 554) (Block.add data16_6 (Block.part data16_7 0 9)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3433 554 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 9 (by decide +kernel))))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 2771 1216) (Block.part data16_5 0 3433))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 2771 1216 (by decide +kernel)) (Block.ok.part holds16_5 0 3433 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 2135 1852) (Block.part data16_4 0 2771))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 2135 1852 (by decide +kernel)) (Block.ok.part holds16_4 0 2771 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 1514 2473) (Block.part data16_3 0 2135))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 1514 2473 (by decide +kernel)) (Block.ok.part holds16_3 0 2135 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 848 3139) (Block.part data16_2 0 1514))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 848 3139 (by decide +kernel)) (Block.ok.part holds16_2 0 1514 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 848))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 848 (by decide +kernel)))

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_25 2946 1060) data15_26)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 2946 1060 (by decide +kernel)) holds15_26)

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_24 1940 2066) (Block.part data15_25 0 2946))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 1940 2066 (by decide +kernel)) (Block.ok.part holds15_25 0 2946 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_23 971 3034) (Block.part data15_24 0 1940))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 971 3034 (by decide +kernel)) (Block.ok.part holds15_24 0 1940 (by decide +kernel)))
