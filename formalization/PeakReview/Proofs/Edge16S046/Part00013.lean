module

public import PeakReview.Proofs.Edge16S046.Part00006

/-! Terminal root 16. The kernel checks every transition on 165,128 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S046
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_12 3005 769) (Block.part data22_13 0 2145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 3005 769 (by decide +kernel)) (Block.ok.part holds22_13 0 2145 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_11 3710 65) (Block.part data22_12 0 3005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 3710 65 (by decide +kernel)) (Block.ok.part holds22_12 0 3005 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.part data22_11 702 3008)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_11 702 3008 (by decide +kernel))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_10 1681 2093) (Block.part data22_11 0 702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1681 2093 (by decide +kernel)) (Block.ok.part holds22_11 0 702 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_9 2832 943) (Block.part data22_10 0 1681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2832 943 (by decide +kernel)) (Block.ok.part holds22_10 0 1681 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.part data22_9 170 2662)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_9 170 2662 (by decide +kernel))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_8 1348 2426) (Block.part data22_9 0 170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1348 2426 (by decide +kernel)) (Block.ok.part holds22_9 0 170 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_7 2630 1145) (Block.part data22_8 0 1348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2630 1145 (by decide +kernel)) (Block.ok.part holds22_8 0 1348 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.part data22_7 189 2441)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 189 2441 (by decide +kernel))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_6 1496 2278) (Block.part data22_7 0 189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1496 2278 (by decide +kernel)) (Block.ok.part holds22_7 0 189 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 2943 832) (Block.part data22_6 0 1496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2943 832 (by decide +kernel)) (Block.ok.part holds22_6 0 1496 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.part data22_5 625 2318)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 625 2318 (by decide +kernel))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_4 1761 2013) (Block.part data22_5 0 625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1761 2013 (by decide +kernel)) (Block.ok.part holds22_5 0 625 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 2527 1248) (Block.part data22_4 0 1761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2527 1248 (by decide +kernel)) (Block.ok.part holds22_4 0 1761 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 3437 337) (Block.part data22_3 0 2527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3437 337 (by decide +kernel)) (Block.ok.part holds22_3 0 2527 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.part data22_2 641 2796)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 641 2796 (by decide +kernel))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 1592 2183) (Block.part data22_2 0 641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 1592 2183 (by decide +kernel)) (Block.ok.part holds22_2 0 641 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2497 1277) (Block.part data22_1 0 1592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2497 1277 (by decide +kernel)) (Block.ok.part holds22_1 0 1592 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2497)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2497 (by decide +kernel))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.part data21_20 551 3439)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_20 551 3439 (by decide +kernel))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_19 1144 2846) (Block.part data21_20 0 551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 1144 2846 (by decide +kernel)) (Block.ok.part holds21_20 0 551 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_18 1581 2408) (Block.part data21_19 0 1144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 1581 2408 (by decide +kernel)) (Block.ok.part holds21_19 0 1144 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_17 2157 1833) (Block.part data21_18 0 1581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 2157 1833 (by decide +kernel)) (Block.ok.part holds21_18 0 1581 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_16 2729 1260) (Block.part data21_17 0 2157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 2729 1260 (by decide +kernel)) (Block.ok.part holds21_17 0 2157 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_15 3517 473) (Block.part data21_16 0 2729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 3517 473 (by decide +kernel)) (Block.ok.part holds21_16 0 2729 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.part data21_15 308 3209)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_15 308 3209 (by decide +kernel))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_14 1228 2761) (Block.part data21_15 0 308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1228 2761 (by decide +kernel)) (Block.ok.part holds21_15 0 308 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_13 2200 1790) (Block.part data21_14 0 1228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2200 1790 (by decide +kernel)) (Block.ok.part holds21_14 0 1228 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_12 3190 800) (Block.part data21_13 0 2200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3190 800 (by decide +kernel)) (Block.ok.part holds21_13 0 2200 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.part data21_12 84 3106)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_12 84 3106 (by decide +kernel))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_11 928 3061) (Block.part data21_12 0 84))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 928 3061 (by decide +kernel)) (Block.ok.part holds21_12 0 84 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_10 1727 2263) (Block.part data21_11 0 928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 1727 2263 (by decide +kernel)) (Block.ok.part holds21_11 0 928 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_9 2542 1447) (Block.part data21_10 0 1727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2542 1447 (by decide +kernel)) (Block.ok.part holds21_10 0 1727 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_8 3549 441) (Block.part data21_9 0 2542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3549 441 (by decide +kernel)) (Block.ok.part holds21_9 0 2542 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.part data21_8 688 2861)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 688 2861 (by decide +kernel))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_7 1795 2194) (Block.part data21_8 0 688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1795 2194 (by decide +kernel)) (Block.ok.part holds21_8 0 688 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_6 2813 1177) (Block.part data21_7 0 1795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2813 1177 (by decide +kernel)) (Block.ok.part holds21_7 0 1795 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_5 3811 179) (Block.part data21_6 0 2813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3811 179 (by decide +kernel)) (Block.ok.part holds21_6 0 2813 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.part data21_5 618 3193)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 618 3193 (by decide +kernel))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 1479 2510) (Block.part data21_5 0 618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1479 2510 (by decide +kernel)) (Block.ok.part holds21_5 0 618 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 2397 1593) (Block.part data21_4 0 1479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2397 1593 (by decide +kernel)) (Block.ok.part holds21_4 0 1479 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 3225 764) (Block.part data21_3 0 2397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3225 764 (by decide +kernel)) (Block.ok.part holds21_3 0 2397 (by decide +kernel)))
