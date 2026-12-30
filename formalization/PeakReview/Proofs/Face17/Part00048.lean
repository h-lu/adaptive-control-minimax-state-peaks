module

public import PeakReview.Proofs.Face17.Part00041

/-! Terminal root 17. The kernel checks every transition on 146,855 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face17
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds27_13 : Block.ok 17 data27_13 :=
  Block.pass (b := (Block.add (Block.part data28_13 3104 429) (Block.part data28_14 0 3170))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_13 3104 429 (by decide +kernel)) (Block.ok.part holds28_14 0 3170 (by decide +kernel)))

theorem holds27_12 : Block.ok 17 data27_12 :=
  Block.pass (b := (Block.add (Block.part data28_12 2846 687) (Block.part data28_13 0 3104))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_12 2846 687 (by decide +kernel)) (Block.ok.part holds28_13 0 3104 (by decide +kernel)))

theorem holds27_11 : Block.ok 17 data27_11 :=
  Block.pass (b := (Block.add (Block.part data28_11 2450 1083) (Block.part data28_12 0 2846))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_11 2450 1083 (by decide +kernel)) (Block.ok.part holds28_12 0 2846 (by decide +kernel)))

theorem holds27_10 : Block.ok 17 data27_10 :=
  Block.pass (b := (Block.add (Block.part data28_10 2032 1501) (Block.part data28_11 0 2450))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_10 2032 1501 (by decide +kernel)) (Block.ok.part holds28_11 0 2450 (by decide +kernel)))

theorem holds27_9 : Block.ok 17 data27_9 :=
  Block.pass (b := (Block.add (Block.part data28_9 1706 1827) (Block.part data28_10 0 2032))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_9 1706 1827 (by decide +kernel)) (Block.ok.part holds28_10 0 2032 (by decide +kernel)))

theorem holds27_8 : Block.ok 17 data27_8 :=
  Block.pass (b := (Block.add (Block.part data28_8 1306 2227) (Block.part data28_9 0 1706))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_8 1306 2227 (by decide +kernel)) (Block.ok.part holds28_9 0 1706 (by decide +kernel)))

theorem holds27_7 : Block.ok 17 data27_7 :=
  Block.pass (b := (Block.add (Block.part data28_7 912 2621) (Block.part data28_8 0 1306))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_7 912 2621 (by decide +kernel)) (Block.ok.part holds28_8 0 1306 (by decide +kernel)))

theorem holds27_6 : Block.ok 17 data27_6 :=
  Block.pass (b := (Block.add (Block.part data28_6 617 2916) (Block.part data28_7 0 912))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_6 617 2916 (by decide +kernel)) (Block.ok.part holds28_7 0 912 (by decide +kernel)))

theorem holds27_5 : Block.ok 17 data27_5 :=
  Block.pass (b := (Block.add (Block.part data28_5 293 3240) (Block.part data28_6 0 617))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_5 293 3240 (by decide +kernel)) (Block.ok.part holds28_6 0 617 (by decide +kernel)))

theorem holds27_4 : Block.ok 17 data27_4 :=
  Block.pass (b := (Block.add (Block.part data28_4 61 3472) (Block.part data28_5 0 293))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_4 61 3472 (by decide +kernel)) (Block.ok.part holds28_5 0 293 (by decide +kernel)))

theorem holds27_3 : Block.ok 17 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_2 3486 47) (Block.add data28_3 (Block.part data28_4 0 61)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 3486 47 (by decide +kernel)) (Block.ok.add holds28_3 (Block.ok.part holds28_4 0 61 (by decide +kernel))))

theorem holds27_2 : Block.ok 17 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_1 3529 4) (Block.part data28_2 0 3486))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 3529 4 (by decide +kernel)) (Block.ok.part holds28_2 0 3486 (by decide +kernel)))

theorem holds27_1 : Block.ok 17 data27_1 :=
  Block.pass (b := (Block.part data28_1 37 3492)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_1 37 3492 (by decide +kernel))

theorem holds27_0 : Block.ok 17 data27_0 :=
  Block.pass (b := (Block.add data28_0 (Block.part data28_1 0 37))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add holds28_0 (Block.ok.part holds28_1 0 37 (by decide +kernel)))

theorem holds26_28 : Block.ok 17 data26_28 :=
  Block.pass (b := (Block.add (Block.part data27_31 2861 631) data27_32)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_31 2861 631 (by decide +kernel)) holds27_32)

theorem holds26_27 : Block.ok 17 data26_27 :=
  Block.pass (b := (Block.add (Block.part data27_30 2213 1280) (Block.part data27_31 0 2861))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_30 2213 1280 (by decide +kernel)) (Block.ok.part holds27_31 0 2861 (by decide +kernel)))

theorem holds26_26 : Block.ok 17 data26_26 :=
  Block.pass (b := (Block.add (Block.part data27_29 1544 1948) (Block.part data27_30 0 2213))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_29 1544 1948 (by decide +kernel)) (Block.ok.part holds27_30 0 2213 (by decide +kernel)))

theorem holds26_25 : Block.ok 17 data26_25 :=
  Block.pass (b := (Block.add (Block.part data27_28 926 2566) (Block.part data27_29 0 1544))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_28 926 2566 (by decide +kernel)) (Block.ok.part holds27_29 0 1544 (by decide +kernel)))

theorem holds26_24 : Block.ok 17 data26_24 :=
  Block.pass (b := (Block.add (Block.part data27_27 347 3146) (Block.part data27_28 0 926))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_27 347 3146 (by decide +kernel)) (Block.ok.part holds27_28 0 926 (by decide +kernel)))

theorem holds26_23 : Block.ok 17 data26_23 :=
  Block.pass (b := (Block.add (Block.part data27_26 55 3437) (Block.part data27_27 0 347))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_26 55 3437 (by decide +kernel)) (Block.ok.part holds27_27 0 347 (by decide +kernel)))

theorem holds26_22 : Block.ok 17 data26_22 :=
  Block.pass (b := (Block.add (Block.part data27_24 3452 40) (Block.add data27_25 (Block.part data27_26 0 55)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_24 3452 40 (by decide +kernel)) (Block.ok.add holds27_25 (Block.ok.part holds27_26 0 55 (by decide +kernel))))

theorem holds26_21 : Block.ok 17 data26_21 :=
  Block.pass (b := (Block.add (Block.part data27_23 3390 102) (Block.part data27_24 0 3452))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_23 3390 102 (by decide +kernel)) (Block.ok.part holds27_24 0 3452 (by decide +kernel)))

theorem holds26_20 : Block.ok 17 data26_20 :=
  Block.pass (b := (Block.add (Block.part data27_22 3184 309) (Block.part data27_23 0 3390))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_22 3184 309 (by decide +kernel)) (Block.ok.part holds27_23 0 3390 (by decide +kernel)))

theorem holds26_19 : Block.ok 17 data26_19 :=
  Block.pass (b := (Block.add (Block.part data27_21 2732 760) (Block.part data27_22 0 3184))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_21 2732 760 (by decide +kernel)) (Block.ok.part holds27_22 0 3184 (by decide +kernel)))

theorem holds26_18 : Block.ok 17 data26_18 :=
  Block.pass (b := (Block.add (Block.part data27_20 2213 1280) (Block.part data27_21 0 2732))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_20 2213 1280 (by decide +kernel)) (Block.ok.part holds27_21 0 2732 (by decide +kernel)))

theorem holds26_17 : Block.ok 17 data26_17 :=
  Block.pass (b := (Block.add (Block.part data27_19 1741 1751) (Block.part data27_20 0 2213))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_19 1741 1751 (by decide +kernel)) (Block.ok.part holds27_20 0 2213 (by decide +kernel)))

theorem holds26_16 : Block.ok 17 data26_16 :=
  Block.pass (b := (Block.add (Block.part data27_18 1235 2257) (Block.part data27_19 0 1741))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_18 1235 2257 (by decide +kernel)) (Block.ok.part holds27_19 0 1741 (by decide +kernel)))

theorem holds26_15 : Block.ok 17 data26_15 :=
  Block.pass (b := (Block.add (Block.part data27_17 753 2740) (Block.part data27_18 0 1235))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_17 753 2740 (by decide +kernel)) (Block.ok.part holds27_18 0 1235 (by decide +kernel)))

theorem holds26_14 : Block.ok 17 data26_14 :=
  Block.pass (b := (Block.add (Block.part data27_16 341 3151) (Block.part data27_17 0 753))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_16 341 3151 (by decide +kernel)) (Block.ok.part holds27_17 0 753 (by decide +kernel)))

theorem holds26_13 : Block.ok 17 data26_13 :=
  Block.pass (b := (Block.add (Block.part data27_15 76 3417) (Block.part data27_16 0 341))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_15 76 3417 (by decide +kernel)) (Block.ok.part holds27_16 0 341 (by decide +kernel)))

theorem holds26_12 : Block.ok 17 data26_12 :=
  Block.pass (b := (Block.add (Block.part data27_13 3326 166) (Block.add data27_14 (Block.part data27_15 0 76)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_13 3326 166 (by decide +kernel)) (Block.ok.add holds27_14 (Block.ok.part holds27_15 0 76 (by decide +kernel))))

theorem holds26_11 : Block.ok 17 data26_11 :=
  Block.pass (b := (Block.add (Block.part data27_12 2928 565) (Block.part data27_13 0 3326))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_12 2928 565 (by decide +kernel)) (Block.ok.part holds27_13 0 3326 (by decide +kernel)))

theorem holds26_10 : Block.ok 17 data26_10 :=
  Block.pass (b := (Block.add (Block.part data27_11 2366 1126) (Block.part data27_12 0 2928))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_11 2366 1126 (by decide +kernel)) (Block.ok.part holds27_12 0 2928 (by decide +kernel)))

theorem holds26_9 : Block.ok 17 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_10 1796 1697) (Block.part data27_11 0 2366))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_10 1796 1697 (by decide +kernel)) (Block.ok.part holds27_11 0 2366 (by decide +kernel)))

theorem holds26_8 : Block.ok 17 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_9 1087 2405) (Block.part data27_10 0 1796))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_9 1087 2405 (by decide +kernel)) (Block.ok.part holds27_10 0 1796 (by decide +kernel)))

theorem holds26_7 : Block.ok 17 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_8 407 3085) (Block.part data27_9 0 1087))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 407 3085 (by decide +kernel)) (Block.ok.part holds27_9 0 1087 (by decide +kernel)))

theorem holds26_6 : Block.ok 17 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_6 3285 207) (Block.add data27_7 (Block.part data27_8 0 407)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_6 3285 207 (by decide +kernel)) (Block.ok.add holds27_7 (Block.ok.part holds27_8 0 407 (by decide +kernel))))

theorem holds26_5 : Block.ok 17 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_5 2662 831) (Block.part data27_6 0 3285))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 2662 831 (by decide +kernel)) (Block.ok.part holds27_6 0 3285 (by decide +kernel)))

theorem holds26_4 : Block.ok 17 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_4 1978 1514) (Block.part data27_5 0 2662))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 1978 1514 (by decide +kernel)) (Block.ok.part holds27_5 0 2662 (by decide +kernel)))

theorem holds26_3 : Block.ok 17 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_3 1440 2052) (Block.part data27_4 0 1978))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 1440 2052 (by decide +kernel)) (Block.ok.part holds27_4 0 1978 (by decide +kernel)))

theorem holds26_2 : Block.ok 17 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_2 972 2521) (Block.part data27_3 0 1440))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 972 2521 (by decide +kernel)) (Block.ok.part holds27_3 0 1440 (by decide +kernel)))

theorem holds26_1 : Block.ok 17 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_1 509 2983) (Block.part data27_2 0 972))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 509 2983 (by decide +kernel)) (Block.ok.part holds27_2 0 972 (by decide +kernel)))
