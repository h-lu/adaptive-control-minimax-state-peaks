module

public import PeakReview.Proofs.Edge16S072S006.Part00006

/-! Terminal root 16. The kernel checks every transition on 164,977 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_11 2340 1637) (Block.part data7_12 0 1003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 2340 1637 (by decide +kernel)) (Block.ok.part holds7_12 0 1003 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_10 3863 115) (Block.part data7_11 0 2340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 3863 115 (by decide +kernel)) (Block.ok.part holds7_11 0 2340 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.part data7_10 1466 2397)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_10 1466 2397 (by decide +kernel))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_9 2847 1130) (Block.part data7_10 0 1466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 2847 1130 (by decide +kernel)) (Block.ok.part holds7_10 0 1466 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.part data7_9 108 2739)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_9 108 2739 (by decide +kernel))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_8 1278 2699) (Block.part data7_9 0 108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 1278 2699 (by decide +kernel)) (Block.ok.part holds7_9 0 108 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_7 2469 1509) (Block.part data7_8 0 1278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2469 1509 (by decide +kernel)) (Block.ok.part holds7_8 0 1278 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_6 3625 352) (Block.part data7_7 0 2469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3625 352 (by decide +kernel)) (Block.ok.part holds7_7 0 2469 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.part data7_6 582 3043)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_6 582 3043 (by decide +kernel))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_5 1547 2430) (Block.part data7_6 0 582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 1547 2430 (by decide +kernel)) (Block.ok.part holds7_6 0 582 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_4 2565 1412) (Block.part data7_5 0 1547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2565 1412 (by decide +kernel)) (Block.ok.part holds7_5 0 1547 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_3 3905 73) (Block.part data7_4 0 2565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3905 73 (by decide +kernel)) (Block.ok.part holds7_4 0 2565 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_3 1158 2747)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 1158 2747 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_2 2303 1674) (Block.part data7_3 0 1158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2303 1674 (by decide +kernel)) (Block.ok.part holds7_3 0 1158 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 3620 357) (Block.part data7_2 0 2303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3620 357 (by decide +kernel)) (Block.ok.part holds7_2 0 2303 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_1 1013 2607)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1013 2607 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2274 1703) (Block.part data7_1 0 1013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2274 1703 (by decide +kernel)) (Block.ok.part holds7_1 0 1013 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2274)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2274 (by decide +kernel))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_24 3534 345) data6_25)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 3534 345 (by decide +kernel)) holds6_25)

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_23 3174 705) (Block.part data6_24 0 3534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 3174 705 (by decide +kernel)) (Block.ok.part holds6_24 0 3534 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_22 2732 1147) (Block.part data6_23 0 3174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 2732 1147 (by decide +kernel)) (Block.ok.part holds6_23 0 3174 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_21 2271 1609) (Block.part data6_22 0 2732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 2271 1609 (by decide +kernel)) (Block.ok.part holds6_22 0 2732 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_20 1859 2020) (Block.part data6_21 0 2271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 1859 2020 (by decide +kernel)) (Block.ok.part holds6_21 0 2271 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_19 1622 2257) (Block.part data6_20 0 1859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 1622 2257 (by decide +kernel)) (Block.ok.part holds6_20 0 1859 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_18 1485 2394) (Block.part data6_19 0 1622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 1485 2394 (by decide +kernel)) (Block.ok.part holds6_19 0 1622 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_17 1421 2459) (Block.part data6_18 0 1485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 1421 2459 (by decide +kernel)) (Block.ok.part holds6_18 0 1485 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_16 1468 2411) (Block.part data6_17 0 1421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 1468 2411 (by decide +kernel)) (Block.ok.part holds6_17 0 1421 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_15 1598 2281) (Block.part data6_16 0 1468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 1598 2281 (by decide +kernel)) (Block.ok.part holds6_16 0 1468 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_14 1688 2191) (Block.part data6_15 0 1598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 1688 2191 (by decide +kernel)) (Block.ok.part holds6_15 0 1598 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_13 1555 2324) (Block.part data6_14 0 1688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 1555 2324 (by decide +kernel)) (Block.ok.part holds6_14 0 1688 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_12 1432 2448) (Block.part data6_13 0 1555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 1432 2448 (by decide +kernel)) (Block.ok.part holds6_13 0 1555 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_11 1334 2545) (Block.part data6_12 0 1432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 1334 2545 (by decide +kernel)) (Block.ok.part holds6_12 0 1432 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_10 1173 2706) (Block.part data6_11 0 1334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1173 2706 (by decide +kernel)) (Block.ok.part holds6_11 0 1334 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_9 1055 2824) (Block.part data6_10 0 1173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 1055 2824 (by decide +kernel)) (Block.ok.part holds6_10 0 1173 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_8 1007 2873) (Block.part data6_9 0 1055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 1007 2873 (by decide +kernel)) (Block.ok.part holds6_9 0 1055 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_7 928 2951) (Block.part data6_8 0 1007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 928 2951 (by decide +kernel)) (Block.ok.part holds6_8 0 1007 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 839 3040) (Block.part data6_7 0 928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 839 3040 (by decide +kernel)) (Block.ok.part holds6_7 0 928 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 658 3221) (Block.part data6_6 0 839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 658 3221 (by decide +kernel)) (Block.ok.part holds6_6 0 839 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 391 3489) (Block.part data6_5 0 658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 391 3489 (by decide +kernel)) (Block.ok.part holds6_5 0 658 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 143 3736) (Block.part data6_4 0 391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 143 3736 (by decide +kernel)) (Block.ok.part holds6_4 0 391 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 90 3789) (Block.part data6_3 0 143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 90 3789 (by decide +kernel)) (Block.ok.part holds6_3 0 143 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 3794 85) (Block.add data6_1 (Block.part data6_2 0 90)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3794 85 (by decide +kernel)) (Block.ok.add holds6_1 (Block.ok.part holds6_2 0 90 (by decide +kernel))))
