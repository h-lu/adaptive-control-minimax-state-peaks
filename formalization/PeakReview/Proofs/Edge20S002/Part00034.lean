module

public import PeakReview.Proofs.Edge20S002.Part00027

/-! Terminal root 20. The kernel checks every transition on 167,919 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_29 : Block.ok 20 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_30 2234 1788) (Block.part data16_31 0 2852))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 2234 1788 (by decide +kernel)) (Block.ok.part holds16_31 0 2852 (by decide +kernel)))

theorem holds15_28 : Block.ok 20 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_29 1646 2377) (Block.part data16_30 0 2234))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 1646 2377 (by decide +kernel)) (Block.ok.part holds16_30 0 2234 (by decide +kernel)))

theorem holds15_27 : Block.ok 20 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_28 1142 2881) (Block.part data16_29 0 1646))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 1142 2881 (by decide +kernel)) (Block.ok.part holds16_29 0 1646 (by decide +kernel)))

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_27 681 3341) (Block.part data16_28 0 1142))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 681 3341 (by decide +kernel)) (Block.ok.part holds16_28 0 1142 (by decide +kernel)))

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_26 360 3663) (Block.part data16_27 0 681))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 360 3663 (by decide +kernel)) (Block.ok.part holds16_27 0 681 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_25 13 4010) (Block.part data16_26 0 360))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 13 4010 (by decide +kernel)) (Block.ok.part holds16_26 0 360 (by decide +kernel)))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_23 3729 293) (Block.add data16_24 (Block.part data16_25 0 13)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 3729 293 (by decide +kernel)) (Block.ok.add holds16_24 (Block.ok.part holds16_25 0 13 (by decide +kernel))))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_22 3360 663) (Block.part data16_23 0 3729))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 3360 663 (by decide +kernel)) (Block.ok.part holds16_23 0 3729 (by decide +kernel)))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_21 2990 1033) (Block.part data16_22 0 3360))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 2990 1033 (by decide +kernel)) (Block.ok.part holds16_22 0 3360 (by decide +kernel)))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_20 2798 1224) (Block.part data16_21 0 2990))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 2798 1224 (by decide +kernel)) (Block.ok.part holds16_21 0 2990 (by decide +kernel)))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_19 2600 1423) (Block.part data16_20 0 2798))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 2600 1423 (by decide +kernel)) (Block.ok.part holds16_20 0 2798 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_18 2472 1551) (Block.part data16_19 0 2600))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2472 1551 (by decide +kernel)) (Block.ok.part holds16_19 0 2600 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_17 2308 1714) (Block.part data16_18 0 2472))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 2308 1714 (by decide +kernel)) (Block.ok.part holds16_18 0 2472 (by decide +kernel)))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_16 2177 1846) (Block.part data16_17 0 2308))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 2177 1846 (by decide +kernel)) (Block.ok.part holds16_17 0 2308 (by decide +kernel)))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_15 1908 2115) (Block.part data16_16 0 2177))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 1908 2115 (by decide +kernel)) (Block.ok.part holds16_16 0 2177 (by decide +kernel)))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_14 1533 2490) (Block.part data16_15 0 1908))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 1533 2490 (by decide +kernel)) (Block.ok.part holds16_15 0 1908 (by decide +kernel)))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_13 1230 2792) (Block.part data16_14 0 1533))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 1230 2792 (by decide +kernel)) (Block.ok.part holds16_14 0 1533 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_12 995 3028) (Block.part data16_13 0 1230))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 995 3028 (by decide +kernel)) (Block.ok.part holds16_13 0 1230 (by decide +kernel)))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_11 710 3313) (Block.part data16_12 0 995))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 710 3313 (by decide +kernel)) (Block.ok.part holds16_12 0 995 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_10 402 3620) (Block.part data16_11 0 710))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 402 3620 (by decide +kernel)) (Block.ok.part holds16_11 0 710 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_9 140 3883) (Block.part data16_10 0 402))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 140 3883 (by decide +kernel)) (Block.ok.part holds16_10 0 402 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_8 18 4005) (Block.part data16_9 0 140))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 18 4005 (by decide +kernel)) (Block.ok.part holds16_9 0 140 (by decide +kernel)))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_6 3674 348) (Block.add data16_7 (Block.part data16_8 0 18)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 3674 348 (by decide +kernel)) (Block.ok.add holds16_7 (Block.ok.part holds16_8 0 18 (by decide +kernel))))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_5 3474 549) (Block.part data16_6 0 3674))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3474 549 (by decide +kernel)) (Block.ok.part holds16_6 0 3674 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_4 3247 776) (Block.part data16_5 0 3474))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 3247 776 (by decide +kernel)) (Block.ok.part holds16_5 0 3474 (by decide +kernel)))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_3 3071 951) (Block.part data16_4 0 3247))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3071 951 (by decide +kernel)) (Block.ok.part holds16_4 0 3247 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_2 3110 913) (Block.part data16_3 0 3071))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3110 913 (by decide +kernel)) (Block.ok.part holds16_3 0 3071 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_1 3205 818) (Block.part data16_2 0 3110))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 3205 818 (by decide +kernel)) (Block.ok.part holds16_2 0 3110 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_0 3518 504) (Block.part data16_1 0 3205))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_0 3518 504 (by decide +kernel)) (Block.ok.part holds16_1 0 3205 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 3518)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 3518 (by decide +kernel))

theorem holds14_27 : Block.ok 20 data14_27 :=
  Block.pass (b := (Block.add (Block.part data15_30 3401 602) data15_31)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_30 3401 602 (by decide +kernel)) holds15_31)

theorem holds14_26 : Block.ok 20 data14_26 :=
  Block.pass (b := (Block.add (Block.part data15_29 2639 1364) (Block.part data15_30 0 3401))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_29 2639 1364 (by decide +kernel)) (Block.ok.part holds15_30 0 3401 (by decide +kernel)))

theorem holds14_25 : Block.ok 20 data14_25 :=
  Block.pass (b := (Block.add (Block.part data15_28 1918 2085) (Block.part data15_29 0 2639))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_28 1918 2085 (by decide +kernel)) (Block.ok.part holds15_29 0 2639 (by decide +kernel)))

theorem holds14_24 : Block.ok 20 data14_24 :=
  Block.pass (b := (Block.add (Block.part data15_27 1167 2836) (Block.part data15_28 0 1918))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_27 1167 2836 (by decide +kernel)) (Block.ok.part holds15_28 0 1918 (by decide +kernel)))

theorem holds14_23 : Block.ok 20 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_26 497 3506) (Block.part data15_27 0 1167))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 497 3506 (by decide +kernel)) (Block.ok.part holds15_27 0 1167 (by decide +kernel)))

theorem holds14_22 : Block.ok 20 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_24 3975 28) (Block.add data15_25 (Block.part data15_26 0 497)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 3975 28 (by decide +kernel)) (Block.ok.add holds15_25 (Block.ok.part holds15_26 0 497 (by decide +kernel))))

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_23 3419 584) (Block.part data15_24 0 3975))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 3419 584 (by decide +kernel)) (Block.ok.part holds15_24 0 3975 (by decide +kernel)))

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_22 2884 1119) (Block.part data15_23 0 3419))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 2884 1119 (by decide +kernel)) (Block.ok.part holds15_23 0 3419 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_21 2303 1700) (Block.part data15_22 0 2884))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 2303 1700 (by decide +kernel)) (Block.ok.part holds15_22 0 2884 (by decide +kernel)))

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_20 1735 2268) (Block.part data15_21 0 2303))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 1735 2268 (by decide +kernel)) (Block.ok.part holds15_21 0 2303 (by decide +kernel)))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_19 1328 2675) (Block.part data15_20 0 1735))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 1328 2675 (by decide +kernel)) (Block.ok.part holds15_20 0 1735 (by decide +kernel)))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_18 859 3144) (Block.part data15_19 0 1328))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 859 3144 (by decide +kernel)) (Block.ok.part holds15_19 0 1328 (by decide +kernel)))
