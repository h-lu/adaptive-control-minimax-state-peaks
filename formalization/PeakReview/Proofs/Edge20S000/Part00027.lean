module

public import PeakReview.Proofs.Edge20S000.Part00020

/-! Terminal root 20. The kernel checks every transition on 167,087 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_27 2440 1472) (Block.part data17_28 0 2809))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 2440 1472 (by decide +kernel)) (Block.ok.part holds17_28 0 2809 (by decide +kernel)))

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_26 2087 1825) (Block.part data17_27 0 2440))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 2087 1825 (by decide +kernel)) (Block.ok.part holds17_27 0 2440 (by decide +kernel)))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_25 1688 2225) (Block.part data17_26 0 2087))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 1688 2225 (by decide +kernel)) (Block.ok.part holds17_26 0 2087 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_24 1347 2565) (Block.part data17_25 0 1688))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 1347 2565 (by decide +kernel)) (Block.ok.part holds17_25 0 1688 (by decide +kernel)))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_23 1206 2706) (Block.part data17_24 0 1347))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 1206 2706 (by decide +kernel)) (Block.ok.part holds17_24 0 1347 (by decide +kernel)))

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_22 953 2960) (Block.part data17_23 0 1206))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 953 2960 (by decide +kernel)) (Block.ok.part holds17_23 0 1206 (by decide +kernel)))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_21 772 3140) (Block.part data17_22 0 953))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 772 3140 (by decide +kernel)) (Block.ok.part holds17_22 0 953 (by decide +kernel)))

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_20 666 3246) (Block.part data17_21 0 772))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 666 3246 (by decide +kernel)) (Block.ok.part holds17_21 0 772 (by decide +kernel)))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_19 590 3323) (Block.part data17_20 0 666))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 590 3323 (by decide +kernel)) (Block.ok.part holds17_20 0 666 (by decide +kernel)))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_18 523 3389) (Block.part data17_19 0 590))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 523 3389 (by decide +kernel)) (Block.ok.part holds17_19 0 590 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_17 511 3401) (Block.part data17_18 0 523))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 511 3401 (by decide +kernel)) (Block.ok.part holds17_18 0 523 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_16 437 3476) (Block.part data17_17 0 511))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 437 3476 (by decide +kernel)) (Block.ok.part holds17_17 0 511 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_15 410 3502) (Block.part data17_16 0 437))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 410 3502 (by decide +kernel)) (Block.ok.part holds17_16 0 437 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_14 570 3343) (Block.part data17_15 0 410))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 570 3343 (by decide +kernel)) (Block.ok.part holds17_15 0 410 (by decide +kernel)))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_13 650 3262) (Block.part data17_14 0 570))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 650 3262 (by decide +kernel)) (Block.ok.part holds17_14 0 570 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_12 1011 2901) (Block.part data17_13 0 650))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 1011 2901 (by decide +kernel)) (Block.ok.part holds17_13 0 650 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_11 1249 2664) (Block.part data17_12 0 1011))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 1249 2664 (by decide +kernel)) (Block.ok.part holds17_12 0 1011 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_10 1398 2514) (Block.part data17_11 0 1249))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1398 2514 (by decide +kernel)) (Block.ok.part holds17_11 0 1249 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_9 1475 2437) (Block.part data17_10 0 1398))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 1475 2437 (by decide +kernel)) (Block.ok.part holds17_10 0 1398 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_8 1575 2338) (Block.part data17_9 0 1475))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 1575 2338 (by decide +kernel)) (Block.ok.part holds17_9 0 1475 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_7 1784 2128) (Block.part data17_8 0 1575))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1784 2128 (by decide +kernel)) (Block.ok.part holds17_8 0 1575 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_6 1805 2107) (Block.part data17_7 0 1784))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1805 2107 (by decide +kernel)) (Block.ok.part holds17_7 0 1784 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_5 2103 1810) (Block.part data17_6 0 1805))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2103 1810 (by decide +kernel)) (Block.ok.part holds17_6 0 1805 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 2402 1510) (Block.part data17_5 0 2103))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 2402 1510 (by decide +kernel)) (Block.ok.part holds17_5 0 2103 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 2518 1394) (Block.part data17_4 0 2402))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 2518 1394 (by decide +kernel)) (Block.ok.part holds17_4 0 2402 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 2850 1063) (Block.part data17_3 0 2518))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2850 1063 (by decide +kernel)) (Block.ok.part holds17_3 0 2518 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3216 696) (Block.part data17_2 0 2850))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3216 696 (by decide +kernel)) (Block.ok.part holds17_2 0 2850 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3548 364) (Block.part data17_1 0 3216))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3548 364 (by decide +kernel)) (Block.ok.part holds17_1 0 3216 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3548)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3548 (by decide +kernel))

theorem holds15_27 : Block.ok 20 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_29 3008 994) data16_30)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 3008 994 (by decide +kernel)) holds16_30)

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_28 2154 1848) (Block.part data16_29 0 3008))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 2154 1848 (by decide +kernel)) (Block.ok.part holds16_29 0 3008 (by decide +kernel)))

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_27 1333 2669) (Block.part data16_28 0 2154))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 1333 2669 (by decide +kernel)) (Block.ok.part holds16_28 0 2154 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_26 397 3605) (Block.part data16_27 0 1333))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 397 3605 (by decide +kernel)) (Block.ok.part holds16_27 0 1333 (by decide +kernel)))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_24 3468 534) (Block.add data16_25 (Block.part data16_26 0 397)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 3468 534 (by decide +kernel)) (Block.ok.add holds16_25 (Block.ok.part holds16_26 0 397 (by decide +kernel))))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_23 2686 1317) (Block.part data16_24 0 3468))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 2686 1317 (by decide +kernel)) (Block.ok.part holds16_24 0 3468 (by decide +kernel)))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_22 2011 1991) (Block.part data16_23 0 2686))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 2011 1991 (by decide +kernel)) (Block.ok.part holds16_23 0 2686 (by decide +kernel)))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_21 1352 2650) (Block.part data16_22 0 2011))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 1352 2650 (by decide +kernel)) (Block.ok.part holds16_22 0 2011 (by decide +kernel)))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_20 946 3056) (Block.part data16_21 0 1352))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 946 3056 (by decide +kernel)) (Block.ok.part holds16_21 0 1352 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_19 505 3497) (Block.part data16_20 0 946))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 505 3497 (by decide +kernel)) (Block.ok.part holds16_20 0 946 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_18 196 3806) (Block.part data16_19 0 505))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 196 3806 (by decide +kernel)) (Block.ok.part holds16_19 0 505 (by decide +kernel)))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_16 3824 178) (Block.add data16_17 (Block.part data16_18 0 196)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 3824 178 (by decide +kernel)) (Block.ok.add holds16_17 (Block.ok.part holds16_18 0 196 (by decide +kernel))))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_15 3395 608) (Block.part data16_16 0 3824))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3395 608 (by decide +kernel)) (Block.ok.part holds16_16 0 3824 (by decide +kernel)))
