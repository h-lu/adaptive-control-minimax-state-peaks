module

public import PeakReview.Proofs.Edge16S098.Part00055

/-! Terminal root 16. The kernel checks every transition on 168,221 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S098
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_29 3705 244) (Block.add data19_30 (Block.part data19_31 0 937)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 3705 244 (by decide +kernel)) (Block.ok.add holds19_30 (Block.ok.part holds19_31 0 937 (by decide +kernel))))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_28 2665 1284) (Block.part data19_29 0 3705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 2665 1284 (by decide +kernel)) (Block.ok.part holds19_29 0 3705 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_27 1600 2348) (Block.part data19_28 0 2665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 1600 2348 (by decide +kernel)) (Block.ok.part holds19_28 0 2665 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_26 651 3298) (Block.part data19_27 0 1600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 651 3298 (by decide +kernel)) (Block.ok.part holds19_27 0 1600 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_24 3583 366) (Block.add data19_25 (Block.part data19_26 0 651)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 3583 366 (by decide +kernel)) (Block.ok.add holds19_25 (Block.ok.part holds19_26 0 651 (by decide +kernel))))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_23 2570 1378) (Block.part data19_24 0 3583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 2570 1378 (by decide +kernel)) (Block.ok.part holds19_24 0 3583 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_22 1465 2484) (Block.part data19_23 0 2570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 1465 2484 (by decide +kernel)) (Block.ok.part holds19_23 0 2570 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_21 404 3545) (Block.part data19_22 0 1465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 404 3545 (by decide +kernel)) (Block.ok.part holds19_22 0 1465 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_19 3352 596) (Block.add data19_20 (Block.part data19_21 0 404)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 3352 596 (by decide +kernel)) (Block.ok.add holds19_20 (Block.ok.part holds19_21 0 404 (by decide +kernel))))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_18 2328 1621) (Block.part data19_19 0 3352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2328 1621 (by decide +kernel)) (Block.ok.part holds19_19 0 3352 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_17 1479 2470) (Block.part data19_18 0 2328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 1479 2470 (by decide +kernel)) (Block.ok.part holds19_18 0 2328 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_16 645 3304) (Block.part data19_17 0 1479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 645 3304 (by decide +kernel)) (Block.ok.part holds19_17 0 1479 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_14 3700 249) (Block.add data19_15 (Block.part data19_16 0 645)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 3700 249 (by decide +kernel)) (Block.ok.add holds19_15 (Block.ok.part holds19_16 0 645 (by decide +kernel))))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_13 3030 919) (Block.part data19_14 0 3700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 3030 919 (by decide +kernel)) (Block.ok.part holds19_14 0 3700 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_12 2430 1519) (Block.part data19_13 0 3030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 2430 1519 (by decide +kernel)) (Block.ok.part holds19_13 0 3030 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_11 1956 1992) (Block.part data19_12 0 2430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1956 1992 (by decide +kernel)) (Block.ok.part holds19_12 0 2430 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_10 1529 2420) (Block.part data19_11 0 1956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1529 2420 (by decide +kernel)) (Block.ok.part holds19_11 0 1956 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_9 1223 2726) (Block.part data19_10 0 1529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1223 2726 (by decide +kernel)) (Block.ok.part holds19_10 0 1529 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 882 3067) (Block.part data19_9 0 1223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 882 3067 (by decide +kernel)) (Block.ok.part holds19_9 0 1223 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 546 3402) (Block.part data19_8 0 882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 546 3402 (by decide +kernel)) (Block.ok.part holds19_8 0 882 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 209 3740) (Block.part data19_7 0 546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 209 3740 (by decide +kernel)) (Block.ok.part holds19_7 0 546 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 35 3914) (Block.part data19_6 0 209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 35 3914 (by decide +kernel)) (Block.ok.part holds19_6 0 209 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 3702 246) (Block.add data19_4 (Block.part data19_5 0 35)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3702 246 (by decide +kernel)) (Block.ok.add holds19_4 (Block.ok.part holds19_5 0 35 (by decide +kernel))))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 3526 423) (Block.part data19_3 0 3702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3526 423 (by decide +kernel)) (Block.ok.part holds19_3 0 3702 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 3481 468) (Block.part data19_2 0 3526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3481 468 (by decide +kernel)) (Block.ok.part holds19_2 0 3526 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3542 406) (Block.part data19_1 0 3481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3542 406 (by decide +kernel)) (Block.ok.part holds19_1 0 3481 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3542)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3542 (by decide +kernel))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_31 2793 1207) data18_32)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 2793 1207 (by decide +kernel)) holds18_32)

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_30 1695 2305) (Block.part data18_31 0 2793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 1695 2305 (by decide +kernel)) (Block.ok.part holds18_31 0 2793 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_29 454 3546) (Block.part data18_30 0 1695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 454 3546 (by decide +kernel)) (Block.ok.part holds18_30 0 1695 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_27 3246 754) (Block.add data18_28 (Block.part data18_29 0 454)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 3246 754 (by decide +kernel)) (Block.ok.add holds18_28 (Block.ok.part holds18_29 0 454 (by decide +kernel))))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_26 1958 2042) (Block.part data18_27 0 3246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 1958 2042 (by decide +kernel)) (Block.ok.part holds18_27 0 3246 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_25 742 3258) (Block.part data18_26 0 1958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 742 3258 (by decide +kernel)) (Block.ok.part holds18_26 0 1958 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_23 3487 513) (Block.add data18_24 (Block.part data18_25 0 742)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 3487 513 (by decide +kernel)) (Block.ok.add holds18_24 (Block.ok.part holds18_25 0 742 (by decide +kernel))))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_22 2466 1534) (Block.part data18_23 0 3487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 2466 1534 (by decide +kernel)) (Block.ok.part holds18_23 0 3487 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_21 1405 2595) (Block.part data18_22 0 2466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1405 2595 (by decide +kernel)) (Block.ok.part holds18_22 0 2466 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_20 315 3685) (Block.part data18_21 0 1405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 315 3685 (by decide +kernel)) (Block.ok.part holds18_21 0 1405 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_18 3335 665) (Block.add data18_19 (Block.part data18_20 0 315)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3335 665 (by decide +kernel)) (Block.ok.add holds18_19 (Block.ok.part holds18_20 0 315 (by decide +kernel))))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_17 2448 1552) (Block.part data18_18 0 3335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2448 1552 (by decide +kernel)) (Block.ok.part holds18_18 0 3335 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_16 1593 2406) (Block.part data18_17 0 2448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1593 2406 (by decide +kernel)) (Block.ok.part holds18_17 0 2448 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_15 797 3203) (Block.part data18_16 0 1593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 797 3203 (by decide +kernel)) (Block.ok.part holds18_16 0 1593 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_14 40 3960) (Block.part data18_15 0 797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 40 3960 (by decide +kernel)) (Block.ok.part holds18_15 0 797 (by decide +kernel)))
