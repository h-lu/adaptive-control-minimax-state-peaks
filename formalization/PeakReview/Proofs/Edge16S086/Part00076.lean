module

public import PeakReview.Proofs.Edge16S086.Part00069

/-! Terminal root 16. The kernel checks every transition on 163,678 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_25 672 3291) (Block.part data16_26 0 2330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 672 3291 (by decide +kernel)) (Block.ok.part holds16_26 0 2330 (by decide +kernel)))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_23 2907 1056) (Block.add data16_24 (Block.part data16_25 0 672)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 2907 1056 (by decide +kernel)) (Block.ok.add holds16_24 (Block.ok.part holds16_25 0 672 (by decide +kernel))))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_22 1194 2770) (Block.part data16_23 0 2907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 1194 2770 (by decide +kernel)) (Block.ok.part holds16_23 0 2907 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_20 3460 504) (Block.add data16_21 (Block.part data16_22 0 1194)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 3460 504 (by decide +kernel)) (Block.ok.add holds16_21 (Block.ok.part holds16_22 0 1194 (by decide +kernel))))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_19 1737 2226) (Block.part data16_20 0 3460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 1737 2226 (by decide +kernel)) (Block.ok.part holds16_20 0 3460 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_18 82 3882) (Block.part data16_19 0 1737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 82 3882 (by decide +kernel)) (Block.ok.part holds16_19 0 1737 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_16 2455 1509) (Block.add data16_17 (Block.part data16_18 0 82)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 2455 1509 (by decide +kernel)) (Block.ok.add holds16_17 (Block.ok.part holds16_18 0 82 (by decide +kernel))))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 897 3066) (Block.part data16_16 0 2455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 897 3066 (by decide +kernel)) (Block.ok.part holds16_16 0 2455 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 3270 694) (Block.add data16_14 (Block.part data16_15 0 897)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 3270 694 (by decide +kernel)) (Block.ok.add holds16_14 (Block.ok.part holds16_15 0 897 (by decide +kernel))))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 1718 2245) (Block.part data16_13 0 3270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 1718 2245 (by decide +kernel)) (Block.ok.part holds16_13 0 3270 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 180 3784) (Block.part data16_12 0 1718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 180 3784 (by decide +kernel)) (Block.ok.part holds16_12 0 1718 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 2551 1413) (Block.add data16_10 (Block.part data16_11 0 180)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 2551 1413 (by decide +kernel)) (Block.ok.add holds16_10 (Block.ok.part holds16_11 0 180 (by decide +kernel))))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 1001 2962) (Block.part data16_9 0 2551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 1001 2962 (by decide +kernel)) (Block.ok.part holds16_9 0 2551 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 3446 517) (Block.add data16_7 (Block.part data16_8 0 1001)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 3446 517 (by decide +kernel)) (Block.ok.add holds16_7 (Block.ok.part holds16_8 0 1001 (by decide +kernel))))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 1924 2040) (Block.part data16_6 0 3446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1924 2040 (by decide +kernel)) (Block.ok.part holds16_6 0 3446 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 437 3526) (Block.part data16_5 0 1924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 437 3526 (by decide +kernel)) (Block.ok.part holds16_5 0 1924 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3041 922) (Block.add data16_3 (Block.part data16_4 0 437)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3041 922 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 437 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1599 2365) (Block.part data16_2 0 3041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1599 2365 (by decide +kernel)) (Block.ok.part holds16_2 0 3041 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1599 (by decide +kernel)))

theorem holds14_20 : Block.ok 16 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_27 2569 1353) data15_28)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_27 2569 1353 (by decide +kernel)) holds15_28)

theorem holds14_19 : Block.ok 16 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_26 1082 2840) (Block.part data15_27 0 2569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 1082 2840 (by decide +kernel)) (Block.ok.part holds15_27 0 2569 (by decide +kernel)))

theorem holds14_18 : Block.ok 16 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_24 3646 275) (Block.add data15_25 (Block.part data15_26 0 1082)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 3646 275 (by decide +kernel)) (Block.ok.add holds15_25 (Block.ok.part holds15_26 0 1082 (by decide +kernel))))

theorem holds14_17 : Block.ok 16 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_23 2224 1698) (Block.part data15_24 0 3646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 2224 1698 (by decide +kernel)) (Block.ok.part holds15_24 0 3646 (by decide +kernel)))

theorem holds14_16 : Block.ok 16 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_22 790 3132) (Block.part data15_23 0 2224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 790 3132 (by decide +kernel)) (Block.ok.part holds15_23 0 2224 (by decide +kernel)))

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_20 3213 709) (Block.add data15_21 (Block.part data15_22 0 790)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 3213 709 (by decide +kernel)) (Block.ok.add holds15_21 (Block.ok.part holds15_22 0 790 (by decide +kernel))))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_19 1674 2247) (Block.part data15_20 0 3213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 1674 2247 (by decide +kernel)) (Block.ok.part holds15_20 0 3213 (by decide +kernel)))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_18 200 3722) (Block.part data15_19 0 1674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 200 3722 (by decide +kernel)) (Block.ok.part holds15_19 0 1674 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_16 2594 1328) (Block.add data15_17 (Block.part data15_18 0 200)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 2594 1328 (by decide +kernel)) (Block.ok.add holds15_17 (Block.ok.part holds15_18 0 200 (by decide +kernel))))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_15 1094 2828) (Block.part data15_16 0 2594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 1094 2828 (by decide +kernel)) (Block.ok.part holds15_16 0 2594 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 3454 468) (Block.add data15_14 (Block.part data15_15 0 1094)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 3454 468 (by decide +kernel)) (Block.ok.add holds15_14 (Block.ok.part holds15_15 0 1094 (by decide +kernel))))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_12 1967 1955) (Block.part data15_13 0 3454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 1967 1955 (by decide +kernel)) (Block.ok.part holds15_13 0 3454 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_11 462 3460) (Block.part data15_12 0 1967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 462 3460 (by decide +kernel)) (Block.ok.part holds15_12 0 1967 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 2837 1084) (Block.add data15_10 (Block.part data15_11 0 462)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 2837 1084 (by decide +kernel)) (Block.ok.add holds15_10 (Block.ok.part holds15_11 0 462 (by decide +kernel))))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 1311 2611) (Block.part data15_9 0 2837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 1311 2611 (by decide +kernel)) (Block.ok.part holds15_9 0 2837 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 3675 247) (Block.add data15_7 (Block.part data15_8 0 1311)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 3675 247 (by decide +kernel)) (Block.ok.add holds15_7 (Block.ok.part holds15_8 0 1311 (by decide +kernel))))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 2144 1778) (Block.part data15_6 0 3675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2144 1778 (by decide +kernel)) (Block.ok.part holds15_6 0 3675 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 540 3381) (Block.part data15_5 0 2144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 540 3381 (by decide +kernel)) (Block.ok.part holds15_5 0 2144 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2907 1015) (Block.add data15_3 (Block.part data15_4 0 540)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2907 1015 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 540 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1532 2390) (Block.part data15_2 0 2907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1532 2390 (by decide +kernel)) (Block.ok.part holds15_2 0 2907 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1532 (by decide +kernel)))

theorem holds13_15 : Block.ok 16 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_19 2989 877) data14_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 2989 877 (by decide +kernel)) holds14_20)

theorem holds13_14 : Block.ok 16 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_18 2045 1822) (Block.part data14_19 0 2989))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 2045 1822 (by decide +kernel)) (Block.ok.part holds14_19 0 2989 (by decide +kernel)))
