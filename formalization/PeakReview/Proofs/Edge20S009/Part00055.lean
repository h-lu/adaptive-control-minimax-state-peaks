module

public import PeakReview.Proofs.Edge20S009.Part00048

/-! Terminal root 20. The kernel checks every transition on 164,536 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_26 : Block.ok 20 data14_26 :=
  Block.pass (b := (Block.add (Block.part data15_32 714 3233) (Block.part data15_33 0 1809))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_32 714 3233 (by decide +kernel)) (Block.ok.part holds15_33 0 1809 (by decide +kernel)))

theorem holds14_25 : Block.ok 20 data14_25 :=
  Block.pass (b := (Block.add (Block.part data15_30 3536 411) (Block.add data15_31 (Block.part data15_32 0 714)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_30 3536 411 (by decide +kernel)) (Block.ok.add holds15_31 (Block.ok.part holds15_32 0 714 (by decide +kernel))))

theorem holds14_24 : Block.ok 20 data14_24 :=
  Block.pass (b := (Block.add (Block.part data15_29 2526 1421) (Block.part data15_30 0 3536))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_29 2526 1421 (by decide +kernel)) (Block.ok.part holds15_30 0 3536 (by decide +kernel)))

theorem holds14_23 : Block.ok 20 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_28 1531 2416) (Block.part data15_29 0 2526))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_28 1531 2416 (by decide +kernel)) (Block.ok.part holds15_29 0 2526 (by decide +kernel)))

theorem holds14_22 : Block.ok 20 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_27 486 3460) (Block.part data15_28 0 1531))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_27 486 3460 (by decide +kernel)) (Block.ok.part holds15_28 0 1531 (by decide +kernel)))

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_25 3304 643) (Block.add data15_26 (Block.part data15_27 0 486)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 3304 643 (by decide +kernel)) (Block.ok.add holds15_26 (Block.ok.part holds15_27 0 486 (by decide +kernel))))

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_24 2139 1808) (Block.part data15_25 0 3304))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 2139 1808 (by decide +kernel)) (Block.ok.part holds15_25 0 3304 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_23 911 3036) (Block.part data15_24 0 2139))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 911 3036 (by decide +kernel)) (Block.ok.part holds15_24 0 2139 (by decide +kernel)))

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_21 3812 135) (Block.add data15_22 (Block.part data15_23 0 911)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 3812 135 (by decide +kernel)) (Block.ok.add holds15_22 (Block.ok.part holds15_23 0 911 (by decide +kernel))))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_20 2770 1177) (Block.part data15_21 0 3812))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 2770 1177 (by decide +kernel)) (Block.ok.part holds15_21 0 3812 (by decide +kernel)))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_19 1978 1969) (Block.part data15_20 0 2770))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 1978 1969 (by decide +kernel)) (Block.ok.part holds15_20 0 2770 (by decide +kernel)))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_18 1080 2866) (Block.part data15_19 0 1978))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 1080 2866 (by decide +kernel)) (Block.ok.part holds15_19 0 1978 (by decide +kernel)))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_17 100 3847) (Block.part data15_18 0 1080))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 100 3847 (by decide +kernel)) (Block.ok.part holds15_18 0 1080 (by decide +kernel)))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_15 3099 848) (Block.add data15_16 (Block.part data15_17 0 100)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 3099 848 (by decide +kernel)) (Block.ok.add holds15_16 (Block.ok.part holds15_17 0 100 (by decide +kernel))))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_14 2250 1697) (Block.part data15_15 0 3099))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 2250 1697 (by decide +kernel)) (Block.ok.part holds15_15 0 3099 (by decide +kernel)))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_13 1362 2584) (Block.part data15_14 0 2250))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 1362 2584 (by decide +kernel)) (Block.ok.part holds15_14 0 2250 (by decide +kernel)))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 630 3317) (Block.part data15_13 0 1362))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 630 3317 (by decide +kernel)) (Block.ok.part holds15_13 0 1362 (by decide +kernel)))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_10 3850 97) (Block.add data15_11 (Block.part data15_12 0 630)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 3850 97 (by decide +kernel)) (Block.ok.add holds15_11 (Block.ok.part holds15_12 0 630 (by decide +kernel))))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 3014 932) (Block.part data15_10 0 3850))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 3014 932 (by decide +kernel)) (Block.ok.part holds15_10 0 3850 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 2101 1846) (Block.part data15_9 0 3014))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 2101 1846 (by decide +kernel)) (Block.ok.part holds15_9 0 3014 (by decide +kernel)))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 1160 2787) (Block.part data15_8 0 2101))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 1160 2787 (by decide +kernel)) (Block.ok.part holds15_8 0 2101 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 177 3770) (Block.part data15_7 0 1160))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 177 3770 (by decide +kernel)) (Block.ok.part holds15_7 0 1160 (by decide +kernel)))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 3168 778) (Block.add data15_5 (Block.part data15_6 0 177)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 3168 778 (by decide +kernel)) (Block.ok.add holds15_5 (Block.ok.part holds15_6 0 177 (by decide +kernel))))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 2247 1700) (Block.part data15_4 0 3168))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 2247 1700 (by decide +kernel)) (Block.ok.part holds15_4 0 3168 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 1401 2546) (Block.part data15_3 0 2247))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 1401 2546 (by decide +kernel)) (Block.ok.part holds15_3 0 2247 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 587 3360) (Block.part data15_2 0 1401))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 587 3360 (by decide +kernel)) (Block.ok.part holds15_2 0 1401 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 587))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 587 (by decide +kernel)))

theorem holds13_22 : Block.ok 20 data13_22 :=
  Block.pass (b := (Block.add (Block.part data14_27 2957 980) data14_28)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_27 2957 980 (by decide +kernel)) holds14_28)

theorem holds13_21 : Block.ok 20 data13_21 :=
  Block.pass (b := (Block.add (Block.part data14_26 2044 1893) (Block.part data14_27 0 2957))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_26 2044 1893 (by decide +kernel)) (Block.ok.part holds14_27 0 2957 (by decide +kernel)))

theorem holds13_20 : Block.ok 20 data13_20 :=
  Block.pass (b := (Block.add (Block.part data14_25 1003 2933) (Block.part data14_26 0 2044))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_25 1003 2933 (by decide +kernel)) (Block.ok.part holds14_26 0 2044 (by decide +kernel)))

theorem holds13_19 : Block.ok 20 data13_19 :=
  Block.pass (b := (Block.add (Block.part data14_23 3788 149) (Block.add data14_24 (Block.part data14_25 0 1003)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_23 3788 149 (by decide +kernel)) (Block.ok.add holds14_24 (Block.ok.part holds14_25 0 1003 (by decide +kernel))))

theorem holds13_18 : Block.ok 20 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_22 2833 1104) (Block.part data14_23 0 3788))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_22 2833 1104 (by decide +kernel)) (Block.ok.part holds14_23 0 3788 (by decide +kernel)))

theorem holds13_17 : Block.ok 20 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_21 1647 2289) (Block.part data14_22 0 2833))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 1647 2289 (by decide +kernel)) (Block.ok.part holds14_22 0 2833 (by decide +kernel)))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_20 430 3507) (Block.part data14_21 0 1647))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 430 3507 (by decide +kernel)) (Block.ok.part holds14_21 0 1647 (by decide +kernel)))

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_18 3179 757) (Block.add data14_19 (Block.part data14_20 0 430)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 3179 757 (by decide +kernel)) (Block.ok.add holds14_19 (Block.ok.part holds14_20 0 430 (by decide +kernel))))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_17 2021 1916) (Block.part data14_18 0 3179))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 2021 1916 (by decide +kernel)) (Block.ok.part holds14_18 0 3179 (by decide +kernel)))

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_16 870 3067) (Block.part data14_17 0 2021))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 870 3067 (by decide +kernel)) (Block.ok.part holds14_17 0 2021 (by decide +kernel)))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_14 3781 155) (Block.add data14_15 (Block.part data14_16 0 870)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 3781 155 (by decide +kernel)) (Block.ok.add holds14_15 (Block.ok.part holds14_16 0 870 (by decide +kernel))))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_13 2739 1198) (Block.part data14_14 0 3781))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 2739 1198 (by decide +kernel)) (Block.ok.part holds14_14 0 3781 (by decide +kernel)))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 1646 2291) (Block.part data14_13 0 2739))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 1646 2291 (by decide +kernel)) (Block.ok.part holds14_13 0 2739 (by decide +kernel)))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 548 3389) (Block.part data14_12 0 1646))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 548 3389 (by decide +kernel)) (Block.ok.part holds14_12 0 1646 (by decide +kernel)))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_9 3526 411) (Block.add data14_10 (Block.part data14_11 0 548)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 3526 411 (by decide +kernel)) (Block.ok.add holds14_10 (Block.ok.part holds14_11 0 548 (by decide +kernel))))
