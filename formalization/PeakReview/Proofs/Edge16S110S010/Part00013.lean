module

public import PeakReview.Proofs.Edge16S110S010.Part00006

/-! Terminal root 16. The kernel checks every transition on 164,702 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2321 1616) (Block.part data11_1 0 535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2321 1616 (by decide +kernel)) (Block.ok.part holds11_1 0 535 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2321)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2321 (by decide +kernel))

theorem holds9_27 : Block.ok 16 data9_27 :=
  Block.pass (b := (Block.part data10_17 1387 2426)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_17 1387 2426 (by decide +kernel))

theorem holds9_26 : Block.ok 16 data9_26 :=
  Block.pass (b := (Block.add (Block.part data10_16 2724 1088) (Block.part data10_17 0 1387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_16 2724 1088 (by decide +kernel)) (Block.ok.part holds10_17 0 1387 (by decide +kernel)))

theorem holds9_25 : Block.ok 16 data9_25 :=
  Block.pass (b := (Block.part data10_16 143 2581)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_16 143 2581 (by decide +kernel))

theorem holds9_24 : Block.ok 16 data9_24 :=
  Block.pass (b := (Block.add (Block.part data10_15 1469 2343) (Block.part data10_16 0 143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 1469 2343 (by decide +kernel)) (Block.ok.part holds10_16 0 143 (by decide +kernel)))

theorem holds9_23 : Block.ok 16 data9_23 :=
  Block.pass (b := (Block.add (Block.part data10_14 2895 917) (Block.part data10_15 0 1469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 2895 917 (by decide +kernel)) (Block.ok.part holds10_15 0 1469 (by decide +kernel)))

theorem holds9_22 : Block.ok 16 data9_22 :=
  Block.pass (b := (Block.part data10_14 531 2364)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_14 531 2364 (by decide +kernel))

theorem holds9_21 : Block.ok 16 data9_21 :=
  Block.pass (b := (Block.add (Block.part data10_13 1909 1903) (Block.part data10_14 0 531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 1909 1903 (by decide +kernel)) (Block.ok.part holds10_14 0 531 (by decide +kernel)))

theorem holds9_20 : Block.ok 16 data9_20 :=
  Block.pass (b := (Block.add (Block.part data10_12 3252 560) (Block.part data10_13 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 3252 560 (by decide +kernel)) (Block.ok.part holds10_13 0 1909 (by decide +kernel)))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.part data10_12 696 2556)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_12 696 2556 (by decide +kernel))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_11 1637 2175) (Block.part data10_12 0 696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 1637 2175 (by decide +kernel)) (Block.ok.part holds10_12 0 696 (by decide +kernel)))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_10 2738 1074) (Block.part data10_11 0 1637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 2738 1074 (by decide +kernel)) (Block.ok.part holds10_11 0 1637 (by decide +kernel)))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.part data10_10 88 2650)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_10 88 2650 (by decide +kernel))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_9 1226 2586) (Block.part data10_10 0 88))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 1226 2586 (by decide +kernel)) (Block.ok.part holds10_10 0 88 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_8 2428 1385) (Block.part data10_9 0 1226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 2428 1385 (by decide +kernel)) (Block.ok.part holds10_9 0 1226 (by decide +kernel)))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_7 3607 205) (Block.part data10_8 0 2428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3607 205 (by decide +kernel)) (Block.ok.part holds10_8 0 2428 (by decide +kernel)))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.part data10_7 1058 2549)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 1058 2549 (by decide +kernel))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_6 2347 1465) (Block.part data10_7 0 1058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2347 1465 (by decide +kernel)) (Block.ok.part holds10_7 0 1058 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.part data10_6 30 2317)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 30 2317 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_5 1471 2341) (Block.part data10_6 0 30))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 1471 2341 (by decide +kernel)) (Block.ok.part holds10_6 0 30 (by decide +kernel)))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_4 2817 995) (Block.part data10_5 0 1471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2817 995 (by decide +kernel)) (Block.ok.part holds10_5 0 1471 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.part data10_4 429 2388)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 429 2388 (by decide +kernel))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_3 1873 1939) (Block.part data10_4 0 429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 1873 1939 (by decide +kernel)) (Block.ok.part holds10_4 0 429 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_2 3644 168) (Block.part data10_3 0 1873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3644 168 (by decide +kernel)) (Block.ok.part holds10_3 0 1873 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_2 1537 2107)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1537 2107 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_1 3154 658) (Block.part data10_2 0 1537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3154 658 (by decide +kernel)) (Block.ok.part holds10_2 0 1537 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 928 2226)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 928 2226 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2403 1409) (Block.part data10_1 0 928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2403 1409 (by decide +kernel)) (Block.ok.part holds10_1 0 928 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2403)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2403 (by decide +kernel))

theorem holds8_36 : Block.ok 16 data8_36 :=
  Block.pass (b := (Block.part data9_27 892 3022)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_27 892 3022 (by decide +kernel))

theorem holds8_35 : Block.ok 16 data8_35 :=
  Block.pass (b := (Block.add (Block.part data9_26 1880 2034) (Block.part data9_27 0 892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_26 1880 2034 (by decide +kernel)) (Block.ok.part holds9_27 0 892 (by decide +kernel)))

theorem holds8_34 : Block.ok 16 data8_34 :=
  Block.pass (b := (Block.add (Block.part data9_25 2698 1215) (Block.part data9_26 0 1880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_25 2698 1215 (by decide +kernel)) (Block.ok.part holds9_26 0 1880 (by decide +kernel)))

theorem holds8_33 : Block.ok 16 data8_33 :=
  Block.pass (b := (Block.add (Block.part data9_24 3445 469) (Block.part data9_25 0 2698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_24 3445 469 (by decide +kernel)) (Block.ok.part holds9_25 0 2698 (by decide +kernel)))

theorem holds8_32 : Block.ok 16 data8_32 :=
  Block.pass (b := (Block.part data9_24 381 3064)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_24 381 3064 (by decide +kernel))

theorem holds8_31 : Block.ok 16 data8_31 :=
  Block.pass (b := (Block.add (Block.part data9_23 1286 2628) (Block.part data9_24 0 381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_23 1286 2628 (by decide +kernel)) (Block.ok.part holds9_24 0 381 (by decide +kernel)))

theorem holds8_30 : Block.ok 16 data8_30 :=
  Block.pass (b := (Block.add (Block.part data9_22 2171 1742) (Block.part data9_23 0 1286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_22 2171 1742 (by decide +kernel)) (Block.ok.part holds9_23 0 1286 (by decide +kernel)))

theorem holds8_29 : Block.ok 16 data8_29 :=
  Block.pass (b := (Block.add (Block.part data9_21 3277 637) (Block.part data9_22 0 2171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_21 3277 637 (by decide +kernel)) (Block.ok.part holds9_22 0 2171 (by decide +kernel)))

theorem holds8_28 : Block.ok 16 data8_28 :=
  Block.pass (b := (Block.part data9_21 531 2746)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_21 531 2746 (by decide +kernel))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.add (Block.part data9_20 1494 2419) (Block.part data9_21 0 531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_20 1494 2419 (by decide +kernel)) (Block.ok.part holds9_21 0 531 (by decide +kernel)))

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.add (Block.part data9_19 2355 1559) (Block.part data9_20 0 1494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 2355 1559 (by decide +kernel)) (Block.ok.part holds9_20 0 1494 (by decide +kernel)))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.add (Block.part data9_18 3066 848) (Block.part data9_19 0 2355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 3066 848 (by decide +kernel)) (Block.ok.part holds9_19 0 2355 (by decide +kernel)))
