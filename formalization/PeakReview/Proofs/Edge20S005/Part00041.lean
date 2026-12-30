module

public import PeakReview.Proofs.Edge20S005.Part00034

/-! Terminal root 20. The kernel checks every transition on 165,036 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_24 2056 1849) (Block.part data15_25 0 2996))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 2056 1849 (by decide +kernel)) (Block.ok.part holds15_25 0 2996 (by decide +kernel)))

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_23 1057 2848) (Block.part data15_24 0 2056))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 1057 2848 (by decide +kernel)) (Block.ok.part holds15_24 0 2056 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_22 32 3873) (Block.part data15_23 0 1057))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 32 3873 (by decide +kernel)) (Block.ok.part holds15_23 0 1057 (by decide +kernel)))

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_20 3081 824) (Block.add data15_21 (Block.part data15_22 0 32)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 3081 824 (by decide +kernel)) (Block.ok.add holds15_21 (Block.ok.part holds15_22 0 32 (by decide +kernel))))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_19 2292 1613) (Block.part data15_20 0 3081))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 2292 1613 (by decide +kernel)) (Block.ok.part holds15_20 0 3081 (by decide +kernel)))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_18 1607 2298) (Block.part data15_19 0 2292))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 1607 2298 (by decide +kernel)) (Block.ok.part holds15_19 0 2292 (by decide +kernel)))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_17 993 2912) (Block.part data15_18 0 1607))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 993 2912 (by decide +kernel)) (Block.ok.part holds15_18 0 1607 (by decide +kernel)))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_16 424 3481) (Block.part data15_17 0 993))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 424 3481 (by decide +kernel)) (Block.ok.part holds15_17 0 993 (by decide +kernel)))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_14 3780 125) (Block.add data15_15 (Block.part data15_16 0 424)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 3780 125 (by decide +kernel)) (Block.ok.add holds15_15 (Block.ok.part holds15_16 0 424 (by decide +kernel))))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_13 3110 795) (Block.part data15_14 0 3780))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 3110 795 (by decide +kernel)) (Block.ok.part holds15_14 0 3780 (by decide +kernel)))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_12 2491 1414) (Block.part data15_13 0 3110))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 2491 1414 (by decide +kernel)) (Block.ok.part holds15_13 0 3110 (by decide +kernel)))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_11 1713 2192) (Block.part data15_12 0 2491))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 1713 2192 (by decide +kernel)) (Block.ok.part holds15_12 0 2491 (by decide +kernel)))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_10 941 2964) (Block.part data15_11 0 1713))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 941 2964 (by decide +kernel)) (Block.ok.part holds15_11 0 1713 (by decide +kernel)))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 85 3820) (Block.part data15_10 0 941))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 85 3820 (by decide +kernel)) (Block.ok.part holds15_10 0 941 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_7 3230 675) (Block.add data15_8 (Block.part data15_9 0 85)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 3230 675 (by decide +kernel)) (Block.ok.add holds15_8 (Block.ok.part holds15_9 0 85 (by decide +kernel))))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_6 2579 1326) (Block.part data15_7 0 3230))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 2579 1326 (by decide +kernel)) (Block.ok.part holds15_7 0 3230 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_5 2075 1830) (Block.part data15_6 0 2579))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2075 1830 (by decide +kernel)) (Block.ok.part holds15_6 0 2579 (by decide +kernel)))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 1599 2306) (Block.part data15_5 0 2075))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 1599 2306 (by decide +kernel)) (Block.ok.part holds15_5 0 2075 (by decide +kernel)))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 1187 2718) (Block.part data15_4 0 1599))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 1187 2718 (by decide +kernel)) (Block.ok.part holds15_4 0 1599 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 772 3133) (Block.part data15_3 0 1187))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 772 3133 (by decide +kernel)) (Block.ok.part holds15_3 0 1187 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 351 3554) (Block.part data15_2 0 772))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 351 3554 (by decide +kernel)) (Block.ok.part holds15_2 0 772 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 351))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 351 (by decide +kernel)))

theorem holds13_18 : Block.ok 20 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_21 3209 704) data14_22)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 3209 704 (by decide +kernel)) holds14_22)

theorem holds13_17 : Block.ok 20 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_20 2236 1676) (Block.part data14_21 0 3209))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 2236 1676 (by decide +kernel)) (Block.ok.part holds14_21 0 3209 (by decide +kernel)))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_19 1151 2762) (Block.part data14_20 0 2236))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 1151 2762 (by decide +kernel)) (Block.ok.part holds14_20 0 2236 (by decide +kernel)))

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_18 229 3683) (Block.part data14_19 0 1151))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 229 3683 (by decide +kernel)) (Block.ok.part holds14_19 0 1151 (by decide +kernel)))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_16 3245 667) (Block.add data14_17 (Block.part data14_18 0 229)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 3245 667 (by decide +kernel)) (Block.ok.add holds14_17 (Block.ok.part holds14_18 0 229 (by decide +kernel))))

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_15 2410 1503) (Block.part data14_16 0 3245))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 2410 1503 (by decide +kernel)) (Block.ok.part holds14_16 0 3245 (by decide +kernel)))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_14 1655 2258) (Block.part data14_15 0 2410))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 1655 2258 (by decide +kernel)) (Block.ok.part holds14_15 0 2410 (by decide +kernel)))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_13 1032 2880) (Block.part data14_14 0 1655))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 1032 2880 (by decide +kernel)) (Block.ok.part holds14_14 0 1655 (by decide +kernel)))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 243 3670) (Block.part data14_13 0 1032))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 243 3670 (by decide +kernel)) (Block.ok.part holds14_13 0 1032 (by decide +kernel)))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_10 3377 536) (Block.add data14_11 (Block.part data14_12 0 243)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 3377 536 (by decide +kernel)) (Block.ok.add holds14_11 (Block.ok.part holds14_12 0 243 (by decide +kernel))))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_9 2508 1404) (Block.part data14_10 0 3377))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 2508 1404 (by decide +kernel)) (Block.ok.part holds14_10 0 3377 (by decide +kernel)))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 1556 2357) (Block.part data14_9 0 2508))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 1556 2357 (by decide +kernel)) (Block.ok.part holds14_9 0 2508 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 652 3261) (Block.part data14_8 0 1556))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 652 3261 (by decide +kernel)) (Block.ok.part holds14_8 0 1556 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_5 3834 79) (Block.add data14_6 (Block.part data14_7 0 652)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 3834 79 (by decide +kernel)) (Block.ok.add holds14_6 (Block.ok.part holds14_7 0 652 (by decide +kernel))))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 3091 821) (Block.part data14_5 0 3834))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 3091 821 (by decide +kernel)) (Block.ok.part holds14_5 0 3834 (by decide +kernel)))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2382 1531) (Block.part data14_4 0 3091))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2382 1531 (by decide +kernel)) (Block.ok.part holds14_4 0 3091 (by decide +kernel)))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1702 2210) (Block.part data14_3 0 2382))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1702 2210 (by decide +kernel)) (Block.ok.part holds14_3 0 2382 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 932 2981) (Block.part data14_2 0 1702))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 932 2981 (by decide +kernel)) (Block.ok.part holds14_2 0 1702 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 932))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 932 (by decide +kernel)))

theorem holds12_16 : Block.ok 20 data12_16 :=
  Block.pass (b := (Block.add (Block.part data13_17 3468 483) data13_18)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_17 3468 483 (by decide +kernel)) holds13_18)
