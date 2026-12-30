module

public import PeakReview.Proofs.Edge16S104S010.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,366 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.add (Block.part data9_14 3197 695) (Block.part data9_15 0 1808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 3197 695 (by decide +kernel)) (Block.ok.part holds9_15 0 1808 (by decide +kernel)))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.part data9_14 586 2611)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_14 586 2611 (by decide +kernel))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_13 1841 2051) (Block.part data9_14 0 586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 1841 2051 (by decide +kernel)) (Block.ok.part holds9_14 0 586 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_12 3122 769) (Block.part data9_13 0 1841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 3122 769 (by decide +kernel)) (Block.ok.part holds9_13 0 1841 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.part data9_12 562 2560)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_12 562 2560 (by decide +kernel))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_11 1972 1920) (Block.part data9_12 0 562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 1972 1920 (by decide +kernel)) (Block.ok.part holds9_12 0 562 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_10 3339 553) (Block.part data9_11 0 1972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 3339 553 (by decide +kernel)) (Block.ok.part holds9_11 0 1972 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.part data9_10 765 2574)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_10 765 2574 (by decide +kernel))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_9 2244 1648) (Block.part data9_10 0 765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 2244 1648 (by decide +kernel)) (Block.ok.part holds9_10 0 765 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_8 3764 128) (Block.part data9_9 0 2244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3764 128 (by decide +kernel)) (Block.ok.part holds9_9 0 2244 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.part data9_8 1414 2350)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 1414 2350 (by decide +kernel))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_7 2784 1108) (Block.part data9_8 0 1414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2784 1108 (by decide +kernel)) (Block.ok.part holds9_8 0 1414 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_7 309 2475)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_7 309 2475 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_6 1643 2248) (Block.part data9_7 0 309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1643 2248 (by decide +kernel)) (Block.ok.part holds9_7 0 309 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_5 2922 970) (Block.part data9_6 0 1643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2922 970 (by decide +kernel)) (Block.ok.part holds9_6 0 1643 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_5 283 2639)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 283 2639 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 1470 2422) (Block.part data9_5 0 283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 1470 2422 (by decide +kernel)) (Block.ok.part holds9_5 0 283 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 2723 1169) (Block.part data9_4 0 1470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2723 1169 (by decide +kernel)) (Block.ok.part holds9_4 0 1470 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_3 26 2697)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 26 2697 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_2 1105 2787) (Block.part data9_3 0 26))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1105 2787 (by decide +kernel)) (Block.ok.part holds9_3 0 26 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 2162 1730) (Block.part data9_2 0 1105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2162 1730 (by decide +kernel)) (Block.ok.part holds9_2 0 1105 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 3023 868) (Block.part data9_1 0 2162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3023 868 (by decide +kernel)) (Block.ok.part holds9_1 0 2162 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 3023)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 3023 (by decide +kernel))

theorem holds7_32 : Block.ok 16 data7_32 :=
  Block.pass (b := (Block.part data8_27 423 3546)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_27 423 3546 (by decide +kernel))

theorem holds7_31 : Block.ok 16 data7_31 :=
  Block.pass (b := (Block.add (Block.part data8_26 1056 2913) (Block.part data8_27 0 423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_26 1056 2913 (by decide +kernel)) (Block.ok.part holds8_27 0 423 (by decide +kernel)))

theorem holds7_30 : Block.ok 16 data7_30 :=
  Block.pass (b := (Block.add (Block.part data8_25 1716 2253) (Block.part data8_26 0 1056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_25 1716 2253 (by decide +kernel)) (Block.ok.part holds8_26 0 1056 (by decide +kernel)))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.add (Block.part data8_24 2289 1680) (Block.part data8_25 0 1716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 2289 1680 (by decide +kernel)) (Block.ok.part holds8_25 0 1716 (by decide +kernel)))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_23 2769 1200) (Block.part data8_24 0 2289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 2769 1200 (by decide +kernel)) (Block.ok.part holds8_24 0 2289 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_22 3330 638) (Block.part data8_23 0 2769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 3330 638 (by decide +kernel)) (Block.ok.part holds8_23 0 2769 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.part data8_22 10 3320)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_22 10 3320 (by decide +kernel))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_21 674 3295) (Block.part data8_22 0 10))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 674 3295 (by decide +kernel)) (Block.ok.part holds8_22 0 10 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_20 1431 2538) (Block.part data8_21 0 674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 1431 2538 (by decide +kernel)) (Block.ok.part holds8_21 0 674 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_19 2133 1836) (Block.part data8_20 0 1431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 2133 1836 (by decide +kernel)) (Block.ok.part holds8_20 0 1431 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_18 2869 1100) (Block.part data8_19 0 2133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 2869 1100 (by decide +kernel)) (Block.ok.part holds8_19 0 2133 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_17 3574 395) (Block.part data8_18 0 2869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 3574 395 (by decide +kernel)) (Block.ok.part holds8_18 0 2869 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.part data8_17 216 3358)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_17 216 3358 (by decide +kernel))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_16 587 3381) (Block.part data8_17 0 216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 587 3381 (by decide +kernel)) (Block.ok.part holds8_17 0 216 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_15 1181 2788) (Block.part data8_16 0 587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 1181 2788 (by decide +kernel)) (Block.ok.part holds8_16 0 587 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_14 1853 2116) (Block.part data8_15 0 1181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 1853 2116 (by decide +kernel)) (Block.ok.part holds8_15 0 1181 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_13 2426 1543) (Block.part data8_14 0 1853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 2426 1543 (by decide +kernel)) (Block.ok.part holds8_14 0 1853 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_12 3049 920) (Block.part data8_13 0 2426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 3049 920 (by decide +kernel)) (Block.ok.part holds8_13 0 2426 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_11 3623 345) (Block.part data8_12 0 3049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 3623 345 (by decide +kernel)) (Block.ok.part holds8_12 0 3049 (by decide +kernel)))
