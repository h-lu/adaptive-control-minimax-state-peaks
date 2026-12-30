module

public import PeakReview.Proofs.Edge20S001.Part00034

/-! Terminal root 20. The kernel checks every transition on 165,355 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_12 2565 1424) (Block.part data15_13 0 3253))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 2565 1424 (by decide +kernel)) (Block.ok.part holds15_13 0 3253 (by decide +kernel)))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_11 1897 2093) (Block.part data15_12 0 2565))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 1897 2093 (by decide +kernel)) (Block.ok.part holds15_12 0 2565 (by decide +kernel)))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_10 1324 2665) (Block.part data15_11 0 1897))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 1324 2665 (by decide +kernel)) (Block.ok.part holds15_11 0 1897 (by decide +kernel)))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 804 3186) (Block.part data15_10 0 1324))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 804 3186 (by decide +kernel)) (Block.ok.part holds15_10 0 1324 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 165 3825) (Block.part data15_9 0 804))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 165 3825 (by decide +kernel)) (Block.ok.part holds15_9 0 804 (by decide +kernel)))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_6 3683 307) (Block.add data15_7 (Block.part data15_8 0 165)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 3683 307 (by decide +kernel)) (Block.ok.add holds15_7 (Block.ok.part holds15_8 0 165 (by decide +kernel))))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_5 2989 1000) (Block.part data15_6 0 3683))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2989 1000 (by decide +kernel)) (Block.ok.part holds15_6 0 3683 (by decide +kernel)))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 2274 1716) (Block.part data15_5 0 2989))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 2274 1716 (by decide +kernel)) (Block.ok.part holds15_5 0 2989 (by decide +kernel)))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 1639 2351) (Block.part data15_4 0 2274))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 1639 2351 (by decide +kernel)) (Block.ok.part holds15_4 0 2274 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 1130 2859) (Block.part data15_3 0 1639))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 1130 2859 (by decide +kernel)) (Block.ok.part holds15_3 0 1639 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 502 3488) (Block.part data15_2 0 1130))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 502 3488 (by decide +kernel)) (Block.ok.part holds15_2 0 1130 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 502))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 502 (by decide +kernel)))

theorem holds13_19 : Block.ok 20 data13_19 :=
  Block.pass (b := (Block.add (Block.part data14_22 2874 1116) data14_23)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_22 2874 1116 (by decide +kernel)) holds14_23)

theorem holds13_18 : Block.ok 20 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_21 1957 2032) (Block.part data14_22 0 2874))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 1957 2032 (by decide +kernel)) (Block.ok.part holds14_22 0 2874 (by decide +kernel)))

theorem holds13_17 : Block.ok 20 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_20 1066 2924) (Block.part data14_21 0 1957))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 1066 2924 (by decide +kernel)) (Block.ok.part holds14_21 0 1957 (by decide +kernel)))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_19 179 3810) (Block.part data14_20 0 1066))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 179 3810 (by decide +kernel)) (Block.ok.part holds14_20 0 1066 (by decide +kernel)))

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_17 3357 632) (Block.add data14_18 (Block.part data14_19 0 179)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 3357 632 (by decide +kernel)) (Block.ok.add holds14_18 (Block.ok.part holds14_19 0 179 (by decide +kernel))))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_16 2452 1538) (Block.part data14_17 0 3357))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 2452 1538 (by decide +kernel)) (Block.ok.part holds14_17 0 3357 (by decide +kernel)))

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_15 1801 2188) (Block.part data14_16 0 2452))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 1801 2188 (by decide +kernel)) (Block.ok.part holds14_16 0 2452 (by decide +kernel)))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_14 1216 2774) (Block.part data14_15 0 1801))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 1216 2774 (by decide +kernel)) (Block.ok.part holds14_15 0 1801 (by decide +kernel)))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_13 474 3515) (Block.part data14_14 0 1216))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 474 3515 (by decide +kernel)) (Block.ok.part holds14_14 0 1216 (by decide +kernel)))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_11 3592 398) (Block.add data14_12 (Block.part data14_13 0 474)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 3592 398 (by decide +kernel)) (Block.ok.add holds14_12 (Block.ok.part holds14_13 0 474 (by decide +kernel))))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_10 2817 1172) (Block.part data14_11 0 3592))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 2817 1172 (by decide +kernel)) (Block.ok.part holds14_11 0 3592 (by decide +kernel)))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_9 2084 1906) (Block.part data14_10 0 2817))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 2084 1906 (by decide +kernel)) (Block.ok.part holds14_10 0 2817 (by decide +kernel)))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 1442 2547) (Block.part data14_9 0 2084))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 1442 2547 (by decide +kernel)) (Block.ok.part holds14_9 0 2084 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 723 3267) (Block.part data14_8 0 1442))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 723 3267 (by decide +kernel)) (Block.ok.part holds14_8 0 1442 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_5 3965 25) (Block.add data14_6 (Block.part data14_7 0 723)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 3965 25 (by decide +kernel)) (Block.ok.add holds14_6 (Block.ok.part holds14_7 0 723 (by decide +kernel))))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 3162 827) (Block.part data14_5 0 3965))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 3162 827 (by decide +kernel)) (Block.ok.part holds14_5 0 3965 (by decide +kernel)))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2313 1677) (Block.part data14_4 0 3162))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2313 1677 (by decide +kernel)) (Block.ok.part holds14_4 0 3162 (by decide +kernel)))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1520 2469) (Block.part data14_3 0 2313))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1520 2469 (by decide +kernel)) (Block.ok.part holds14_3 0 2313 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 721 3269) (Block.part data14_2 0 1520))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 721 3269 (by decide +kernel)) (Block.ok.part holds14_2 0 1520 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 721))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 721 (by decide +kernel)))

theorem holds12_16 : Block.ok 20 data12_16 :=
  Block.pass (b := (Block.add (Block.part data13_18 3198 726) data13_19)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_18 3198 726 (by decide +kernel)) holds13_19)

theorem holds12_15 : Block.ok 20 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_17 2518 1405) (Block.part data13_18 0 3198))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_17 2518 1405 (by decide +kernel)) (Block.ok.part holds13_18 0 3198 (by decide +kernel)))

theorem holds12_14 : Block.ok 20 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_16 1865 2059) (Block.part data13_17 0 2518))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 1865 2059 (by decide +kernel)) (Block.ok.part holds13_17 0 2518 (by decide +kernel)))

theorem holds12_13 : Block.ok 20 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_15 1220 2703) (Block.part data13_16 0 1865))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 1220 2703 (by decide +kernel)) (Block.ok.part holds13_16 0 1865 (by decide +kernel)))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_14 476 3448) (Block.part data13_15 0 1220))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 476 3448 (by decide +kernel)) (Block.ok.part holds13_15 0 1220 (by decide +kernel)))

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_12 3762 161) (Block.add data13_13 (Block.part data13_14 0 476)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 3762 161 (by decide +kernel)) (Block.ok.add holds13_13 (Block.ok.part holds13_14 0 476 (by decide +kernel))))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_11 3098 826) (Block.part data13_12 0 3762))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 3098 826 (by decide +kernel)) (Block.ok.part holds13_12 0 3762 (by decide +kernel)))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_10 2454 1469) (Block.part data13_11 0 3098))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 2454 1469 (by decide +kernel)) (Block.ok.part holds13_11 0 3098 (by decide +kernel)))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 1742 2182) (Block.part data13_10 0 2454))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 1742 2182 (by decide +kernel)) (Block.ok.part holds13_10 0 2454 (by decide +kernel)))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 983 2941) (Block.part data13_9 0 1742))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 983 2941 (by decide +kernel)) (Block.ok.part holds13_9 0 1742 (by decide +kernel)))
