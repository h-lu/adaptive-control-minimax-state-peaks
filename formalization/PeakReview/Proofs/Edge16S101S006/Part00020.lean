module

public import PeakReview.Proofs.Edge16S101S006.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,469 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_6 2518 1345) (Block.part data9_7 0 1833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2518 1345 (by decide +kernel)) (Block.ok.part holds9_7 0 1833 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_5 3172 691) (Block.part data9_6 0 2518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 3172 691 (by decide +kernel)) (Block.ok.part holds9_6 0 2518 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 3824 39) (Block.part data9_5 0 3172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3824 39 (by decide +kernel)) (Block.ok.part holds9_5 0 3172 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_4 549 3275)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 549 3275 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_3 1132 2731) (Block.part data9_4 0 549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1132 2731 (by decide +kernel)) (Block.ok.part holds9_4 0 549 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_2 1600 2263) (Block.part data9_3 0 1132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1600 2263 (by decide +kernel)) (Block.ok.part holds9_3 0 1132 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 2315 1548) (Block.part data9_2 0 1600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2315 1548 (by decide +kernel)) (Block.ok.part holds9_2 0 1600 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 3053 810) (Block.part data9_1 0 2315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3053 810 (by decide +kernel)) (Block.ok.part holds9_1 0 2315 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 3053)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 3053 (by decide +kernel))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.part data8_27 100 3865)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_27 100 3865 (by decide +kernel))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_26 171 3793) (Block.part data8_27 0 100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_26 171 3793 (by decide +kernel)) (Block.ok.part holds8_27 0 100 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.add (Block.part data8_25 385 3579) (Block.part data8_26 0 171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_25 385 3579 (by decide +kernel)) (Block.ok.part holds8_26 0 171 (by decide +kernel)))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_24 512 3452) (Block.part data8_25 0 385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 512 3452 (by decide +kernel)) (Block.ok.part holds8_25 0 385 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_23 652 3313) (Block.part data8_24 0 512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 652 3313 (by decide +kernel)) (Block.ok.part holds8_24 0 512 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_22 809 3155) (Block.part data8_23 0 652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 809 3155 (by decide +kernel)) (Block.ok.part holds8_23 0 652 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_21 984 2980) (Block.part data8_22 0 809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 984 2980 (by decide +kernel)) (Block.ok.part holds8_22 0 809 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_20 1106 2858) (Block.part data8_21 0 984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 1106 2858 (by decide +kernel)) (Block.ok.part holds8_21 0 984 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_19 1380 2585) (Block.part data8_20 0 1106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 1380 2585 (by decide +kernel)) (Block.ok.part holds8_20 0 1106 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_18 1713 2251) (Block.part data8_19 0 1380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 1713 2251 (by decide +kernel)) (Block.ok.part holds8_19 0 1380 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_17 2002 1962) (Block.part data8_18 0 1713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 2002 1962 (by decide +kernel)) (Block.ok.part holds8_18 0 1713 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_16 2205 1759) (Block.part data8_17 0 2002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 2205 1759 (by decide +kernel)) (Block.ok.part holds8_17 0 2002 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_15 2338 1627) (Block.part data8_16 0 2205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 2338 1627 (by decide +kernel)) (Block.ok.part holds8_16 0 2205 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_14 2481 1483) (Block.part data8_15 0 2338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2481 1483 (by decide +kernel)) (Block.ok.part holds8_15 0 2338 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_13 2597 1367) (Block.part data8_14 0 2481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 2597 1367 (by decide +kernel)) (Block.ok.part holds8_14 0 2481 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_12 2773 1191) (Block.part data8_13 0 2597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 2773 1191 (by decide +kernel)) (Block.ok.part holds8_13 0 2597 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_11 2932 1033) (Block.part data8_12 0 2773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 2932 1033 (by decide +kernel)) (Block.ok.part holds8_12 0 2773 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_10 2840 1124) (Block.part data8_11 0 2932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2840 1124 (by decide +kernel)) (Block.ok.part holds8_11 0 2932 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_9 2701 1263) (Block.part data8_10 0 2840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2701 1263 (by decide +kernel)) (Block.ok.part holds8_10 0 2840 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_8 2831 1133) (Block.part data8_9 0 2701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 2831 1133 (by decide +kernel)) (Block.ok.part holds8_9 0 2701 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_7 3114 851) (Block.part data8_8 0 2831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 3114 851 (by decide +kernel)) (Block.ok.part holds8_8 0 2831 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_6 3263 701) (Block.part data8_7 0 3114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3263 701 (by decide +kernel)) (Block.ok.part holds8_7 0 3114 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 3308 656) (Block.part data8_6 0 3263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 3308 656 (by decide +kernel)) (Block.ok.part holds8_6 0 3263 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 3341 623) (Block.part data8_5 0 3308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 3341 623 (by decide +kernel)) (Block.ok.part holds8_5 0 3308 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 3366 599) (Block.part data8_4 0 3341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3366 599 (by decide +kernel)) (Block.ok.part holds8_4 0 3341 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 3489 475) (Block.part data8_3 0 3366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 3489 475 (by decide +kernel)) (Block.ok.part holds8_3 0 3366 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 3574 390) (Block.part data8_2 0 3489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3574 390 (by decide +kernel)) (Block.ok.part holds8_2 0 3489 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3705 259) (Block.part data8_1 0 3574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3705 259 (by decide +kernel)) (Block.ok.part holds8_1 0 3574 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3705)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3705 (by decide +kernel))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_27 3704 321) data7_28)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 3704 321 (by decide +kernel)) holds7_28)

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_26 3288 737) (Block.part data7_27 0 3704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 3288 737 (by decide +kernel)) (Block.ok.part holds7_27 0 3704 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_25 2916 1108) (Block.part data7_26 0 3288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 2916 1108 (by decide +kernel)) (Block.ok.part holds7_26 0 3288 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_24 2737 1288) (Block.part data7_25 0 2916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 2737 1288 (by decide +kernel)) (Block.ok.part holds7_25 0 2916 (by decide +kernel)))
